//! BLINCS — strictly Volatile stateless post-quantum digital signatures in Rust
//! (Option 3 + SME2-Contiguous Design X, `SLINCS[BLAKE3]`) + Crosslink weighted PoS multisig.
//!
//! **Scope:** Strictly Volatile-side signer (`has_e_hi = false`, zero on-disk persistence WAL),
//! paired with the unified standalone `#![no_std]` `#![forbid(unsafe_code)]` verifier
//! [`blincs_verify`] that verifies all valid Option 3 + Design X wire signatures across
//! `8 <= H <= 46` (both Volatile and Persistent wire geometries).
//!
//! - **Verifying key ([`SignetId`]):** 24 bytes (`BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`),
//!   canonical 39-character lowercase RFC 4648 Base32.
//! - **Canonical Volatile profile ([`Shape::VOLATILE_10_10_14`]):** `[10, 10, 14]`, `5,972`-byte
//!   signature, `515` short-message Verify compressions, `126.76 b` at `2^30` sigs (`U = 10^12`).
//! - **Crosslink Weighted PoS Multisig ([`crosslink`]):** Exact `u128` quorum verification
//!   (`StrictTwoThirds` & `AtLeastTwoThirds`) with upfront O(1) pre-screening, descending-weight
//!   scheduling, batched `H_VK`, and dual-direction short-circuiting.
//!
//! ```rust
//! # #[cfg(feature = "std")]
//! # {
//! use blincs::{CompactSignet, Shape, Signet, VOLATILE_SIG_LEN};
//!
//! // Fast host signer on a compact Volatile shape:
//! let shape = Shape::pack_const(&[4, 4], false);
//! let signet = Signet::from_seed_with_shape(&[0x42u8; 32], shape);
//! let sig = signet.sign_deterministic_kat(&[0x11u8; 32], b"demo", b"hello BLINCS Option 3");
//! assert!(signet.id().verify(b"demo", b"hello BLINCS Option 3", sig.as_bytes()).is_ok());
//!
//! // Zero-allocation `#![no_std]` CompactSignet (canonical Volatile `[10, 10, 14]`):
//! let compact = CompactSignet::from_seed(&[0x77u8; 32]);
//! let mut out = [0u8; VOLATILE_SIG_LEN];
//! compact.sign_into(&[0x22u8; 32], b"demo", b"compact", &mut out);
//! assert!(compact.id().verify(b"demo", b"compact", &out).is_ok());
//! # }
//! ```

#![cfg_attr(not(feature = "std"), no_std)]
#![deny(unsafe_code)]

mod compact;
mod content;
mod few_time;
mod one_time;
mod params;
#[cfg(feature = "std")]
mod randomness;

pub use blincs_verify::{
    BASE_HEADER_LEN, EXT_HEADER_LEN, InvalidShape, InvalidSignetId, MAX_CTX_LEN, SIGNET_ID_BASE32_LEN, SIGNET_ID_LEN, SUITE_NAME, Shape, SignetId, Sink,
    VOLATILE_SIG_LEN, VerifyError, crosslink,
};
pub use compact::CompactSignet;
pub use params::{InvalidHostShape, MAX_HOST_LAYER_HEIGHT, SEED_LEN, TOP_CACHE_LEN, TOP_CACHE_SLOTS};
#[cfg(feature = "std")]
pub use randomness::Randomness;

use core::error::Error;
use core::fmt;
#[cfg(feature = "glitch-hardening")]
use params::ct_eq_slice;
use params::{SIGNET_ID_LEN as VK_LEN, SecretKey, parse_and_validate_header, verify_core_from_x, wipe_bytes};

/// Error returned by streaming signing (`Signet::sign_with` / `CompactSignet::sign_with_into`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImprintError<E> {
    /// The caller's message producer emitted different bytes on pass 2 than on pass 1.
    StreamChanged,
    /// The caller's message producer returned an error.
    Producer(E),
}

impl<E: fmt::Display> fmt::Display for ImprintError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StreamChanged => f.write_str("stream changed between signing passes"),
            Self::Producer(e) => write!(f, "message producer failed: {e}"),
        }
    }
}

impl<E: Error + 'static> Error for ImprintError<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Producer(e) => Some(e),
            Self::StreamChanged => None,
        }
    }
}

/// Single-owner pre-release verification gate shared by host `Signet` and `#![no_std]`
/// `CompactSignet`: checks optional `glitch-hardening` double-execution equality in constant time,
/// then runs mandatory `VerifyCore` from `x`, wiping output buffer(s) before panicking on any fault.
pub(crate) fn finalize_and_verify_sig(sk: &SecretKey, vk: &[u8; VK_LEN], x: &[u8; 32], sig: &mut [u8], second: Option<&mut [u8]>) {
    #[cfg(feature = "glitch-hardening")]
    if let Some(other) = second {
        if !ct_eq_slice(sig, other) {
            wipe_bytes(sig);
            wipe_bytes(other);
            panic!("BLINCS glitch-hardening double-sign mismatch");
        }
    }
    #[cfg(not(feature = "glitch-hardening"))]
    let _ = second;

    let ok = parse_and_validate_header(sig).is_some_and(|hdr| verify_core_from_x(&sk.pub_on_core(), vk, &hdr, x, sig));
    if !ok {
        wipe_bytes(sig);
        panic!("BLINCS pre-release VerifyCore check failed");
    }
}

#[cfg(feature = "std")]
mod host {
    use super::{
        ImprintError, InvalidHostShape, Randomness, SEED_LEN, Shape, SignetId, VK_LEN, VerifyError, finalize_and_verify_sig, parse_and_validate_header,
    };
    use crate::content::{prepare_sign_slice, prepare_sign_stream};
    use crate::few_time::fors_sign_host;
    use crate::one_time::{TopCache, build_top_cache, sign_hypertree_host};
    use crate::params::{self, BASE_HEADER_LEN as HDR_LEN, FORS_SECTION_LEN, SALT_LEN, SecretKey, compute_vk, ensure_init, parse_selector};
    use core::fmt;

    /// A heap-owned BLINCS Option 3 + Design X wire signature (`5,972` B for canonical Volatile `[10, 10, 14]`).
    #[derive(Clone, PartialEq, Eq)]
    pub struct Imprint(Box<[u8]>);

    impl Imprint {
        /// Construct an `Imprint` from raw wire bytes (validating its Option 3 header and exact length).
        pub fn from_bytes(bytes: &[u8]) -> Result<Self, VerifyError> {
            parse_and_validate_header(bytes).ok_or(VerifyError::InvalidHeader)?;
            Ok(Self(bytes.to_vec().into_boxed_slice()))
        }

        /// Borrow the raw wire bytes.
        #[inline]
        pub fn as_bytes(&self) -> &[u8] {
            &self.0
        }

        /// Return the validated `Shape` carried in `sig[0..4]`.
        #[inline]
        pub fn shape(&self) -> Shape {
            Shape::from_bytes([self.0[0], self.0[1], self.0[2], self.0[3]]).expect("validated shape")
        }
    }

    impl fmt::Debug for Imprint {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "Imprint({} B)", self.0.len())
        }
    }

    /// Host wide-SIMD **Volatile** BLINCS signing key (`32 B` `master_seed` + volatile-RAM `TopCache`).
    ///
    /// Strictly Volatile (`has_e_hi = false`, zero on-disk persistence state). Default profile is
    /// [`Shape::VOLATILE_10_10_14`] (`[10, 10, 14]`, `5,972` B sig, `512 KiB` RAM cache).
    #[derive(Clone)]
    pub struct Signet {
        sk: SecretKey,
        vk: [u8; VK_LEN],
        top_cache: TopCache,
    }

    impl fmt::Debug for Signet {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("Signet").field("id", &self.id()).field("shape", &self.sk.shape()).finish_non_exhaustive()
        }
    }

    impl Signet {
        /// Generate a fresh canonical Volatile `[10, 10, 14]` signing key from `randomness`.
        pub fn generate(randomness: &Randomness) -> Self {
            Self::generate_with_shape(randomness, Shape::VOLATILE_10_10_14)
        }

        /// Fallibly generate a fresh Volatile signing key for any host-supported Volatile `shape`
        /// (`has_e_hi == false` and every layer height `h_l <= MAX_HOST_LAYER_HEIGHT`).
        pub fn try_generate_with_shape(randomness: &Randomness, shape: Shape) -> Result<Self, InvalidHostShape> {
            params::validate_host_shape(shape)?;
            let seed = randomness.draw_for_keygen();
            Self::try_from_seed_with_shape(&seed, shape)
        }

        /// Generate a fresh Volatile signing key for any host-supported Volatile `shape`.
        ///
        /// # Panics
        /// Panics if `shape.has_e_hi()` is true or any layer height exceeds [`crate::MAX_HOST_LAYER_HEIGHT`].
        pub fn generate_with_shape(randomness: &Randomness, shape: Shape) -> Self {
            Self::try_generate_with_shape(randomness, shape).expect("invalid host Volatile Signet shape")
        }

        /// Deterministically derive a canonical Volatile `[10, 10, 14]` keypair from `master_seed`.
        pub fn from_seed(master_seed: &[u8; SEED_LEN]) -> Self {
            Self::from_seed_with_shape(master_seed, Shape::VOLATILE_10_10_14)
        }

        /// Fallibly derive a Volatile keypair for any host-supported Volatile `shape`
        /// (`has_e_hi == false` and every layer height `h_l <= MAX_HOST_LAYER_HEIGHT`).
        pub fn try_from_seed_with_shape(master_seed: &[u8; SEED_LEN], shape: Shape) -> Result<Self, InvalidHostShape> {
            params::validate_host_shape(shape)?;
            ensure_init();
            let sk = SecretKey::derive(*master_seed, shape);
            let top_cache = build_top_cache(&sk);
            let root = top_cache.root();
            let vk = compute_vk(sk.public_seed(), &root, shape.to_bytes());
            Ok(Self { sk, vk, top_cache })
        }

        /// Deterministically derive a Volatile keypair for any host-supported Volatile `shape`.
        ///
        /// # Panics
        /// Panics if `shape.has_e_hi()` is true or any layer height exceeds [`crate::MAX_HOST_LAYER_HEIGHT`].
        pub fn from_seed_with_shape(master_seed: &[u8; SEED_LEN], shape: Shape) -> Self {
            Self::try_from_seed_with_shape(master_seed, shape).expect("invalid host Volatile Signet shape")
        }

        /// Borrow the 32-byte `master_seed`.
        #[inline]
        pub fn seed(&self) -> &[u8; SEED_LEN] {
            self.sk.master_seed()
        }

        /// The key's pure-geometry `Shape`.
        #[inline]
        pub fn shape(&self) -> Shape {
            self.sk.shape()
        }

        /// The 24-byte verifying key (`SignetId`).
        #[inline]
        pub const fn id(&self) -> SignetId {
            SignetId::from_bytes(self.vk)
        }

        /// The 32-byte derived public seed `P`.
        #[inline]
        pub fn public_seed(&self) -> &[u8; 32] {
            self.sk.public_seed()
        }

        /// The 16-byte top Merkle root.
        #[inline]
        pub fn root(&self) -> [u8; 16] {
            self.top_cache.root()
        }

        /// Sign `(ctx, message)` with fresh hedged randomness from `randomness` (fail-closed on RNG error).
        pub fn sign(&self, randomness: &Randomness, ctx: &[u8], message: &[u8]) -> Imprint {
            let opt_rand = randomness.draw();
            let (r, d_msg, x) = prepare_sign_slice(&self.sk, &self.vk, &opt_rand, ctx, message);
            randomness.mix_entropy(&d_msg);
            self.assemble_and_verify(&r, &x)
        }

        /// Two-pass streaming sign over `(ctx, feed)` with fresh hedged randomness from `randomness`.
        pub fn sign_with<E>(
            &self,
            randomness: &Randomness,
            ctx: &[u8],
            feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
        ) -> Result<Imprint, ImprintError<E>> {
            let opt_rand = randomness.draw();
            let (r, d_msg, x) = prepare_sign_stream(&self.sk, &self.vk, &opt_rand, ctx, feed)?;
            randomness.mix_entropy(&d_msg);
            Ok(self.assemble_and_verify(&r, &x))
        }

        /// Deterministic KAT-only signing helper with explicit `opt_rand` (do NOT use in production).
        pub fn sign_deterministic_kat(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> Imprint {
            let (r, _d_msg, x) = prepare_sign_slice(&self.sk, &self.vk, opt_rand, ctx, message);
            self.assemble_and_verify(&r, &x)
        }

        fn assemble_and_verify(&self, r: &[u8; SALT_LEN], x: &[u8; 32]) -> Imprint {
            let mut out = self.assemble_once(r, x);
            #[cfg(feature = "glitch-hardening")]
            let mut second = self.assemble_once(r, x);
            #[cfg(feature = "glitch-hardening")]
            let second_ref: Option<&mut [u8]> = Some(&mut second);
            #[cfg(not(feature = "glitch-hardening"))]
            let second_ref: Option<&mut [u8]> = None;
            finalize_and_verify_sig(&self.sk, &self.vk, x, &mut out, second_ref);
            Imprint(out)
        }

        fn assemble_once(&self, r: &[u8; SALT_LEN], x: &[u8; 32]) -> Box<[u8]> {
            let shape = self.sk.shape();
            let mut out = vec![0u8; shape.sig_len()].into_boxed_slice();
            out[0..4].copy_from_slice(&shape.to_bytes());
            out[4..36].copy_from_slice(self.sk.public_seed());
            out[36..68].copy_from_slice(r);

            let (fors_idx, j) = parse_selector(x, shape, 0);
            let fors_root = fors_sign_host(&self.sk, j, &fors_idx, &mut out[HDR_LEN..HDR_LEN + FORS_SECTION_LEN]);
            sign_hypertree_host(&self.sk, &self.vk, &self.top_cache, j, fors_root, &mut out[HDR_LEN + FORS_SECTION_LEN..]);
            out
        }
    }
}

#[cfg(feature = "std")]
pub use host::{Imprint, Signet};
