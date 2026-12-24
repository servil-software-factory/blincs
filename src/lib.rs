//! BLINCS — strictly Volatile stateless post-quantum digital signatures in Rust
//! (Option 3 + Design X, `SLINCS[BLAKE3]`) with generic weighted-threshold quorum and batch
//! verification ([`quorum`]).
//!
//! **Scope:** Strictly Volatile-side signer (`has_e_hi = false`, zero on-disk signing-state WAL),
//! paired with the unified standalone `#![no_std]` `#![forbid(unsafe_code)]` verifier
//! [`blincs_verify`] that verifies all valid Option 3 + Design X wire signatures across
//! `8 <= H <= 46`.
//!
//! - **Verifying key ([`VerifyingKey`]):** 24 bytes
//!   (`BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`), canonical 39-character lowercase
//!   RFC 4648 Base32.
//! - **Canonical Volatile profile ([`Shape::VOLATILE_10_10_14`]):** `[10, 10, 14]`, `5,972`-byte
//!   signature, `515` short-message Verify compressions, `126.76 b` at `2^30` sigs (`U = 10^12`).
//! - **Weighted quorum & batch verification ([`quorum`]):** Exact `u128` threshold verification
//!   (`StrictTwoThirds`, `AtLeastTwoThirds`, `StrictMajority`, `AtLeast(u128)`) with upfront
//!   `O(1)` pre-screening, descending-weight scheduling, batched `H_VK`, and dual-direction
//!   short-circuiting.
//!
//! ```rust
//! # #[cfg(feature = "std")]
//! # {
//! use blincs::{CompactSigningKey, Shape, SigningKey, VOLATILE_SIG_LEN};
//!
//! // Fast host signing key on a compact Volatile shape:
//! let shape = Shape::pack_const(&[4, 4], false);
//! let sk = SigningKey::from_seed_with_shape(&[0x42u8; 32], shape).unwrap();
//! let sig = sk.sign_deterministic_kat(&[0x11u8; 32], b"demo", b"hello BLINCS Option 3");
//! assert!(sk.verifying_key().verify(b"demo", b"hello BLINCS Option 3", sig.as_bytes()).is_ok());
//!
//! // Zero-allocation `#![no_std]` CompactSigningKey (canonical Volatile `[10, 10, 14]`):
//! let compact = CompactSigningKey::from_seed(&[0x77u8; 32]);
//! let mut out = [0u8; VOLATILE_SIG_LEN];
//! compact.sign_into(&[0x22u8; 32], b"demo", b"compact", &mut out);
//! assert!(compact.verifying_key().verify(b"demo", b"compact", &out).is_ok());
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
    BASE_HEADER_LEN, EXT_HEADER_LEN, InvalidShape, InvalidVerifyingKey, MAX_CTX_LEN, SALT_LEN, SUITE_NAME, Shape, VERIFYING_KEY_BASE32_LEN, VERIFYING_KEY_LEN,
    VOLATILE_SIG_LEN, Verifier, VerifyError, VerifyingKey, quorum,
};
pub use compact::{CompactSigningKey, InvalidCompactCache};
pub use params::{COMPACT_CACHE_LEN, COMPACT_CACHE_SLOTS, InvalidHostShape, MAX_HOST_LAYER_HEIGHT, SEED_LEN};
#[cfg(feature = "std")]
pub use randomness::Randomness;

use core::error::Error;
use core::fmt;
#[cfg(feature = "glitch-hardening")]
use params::ct_eq_slice;
use params::{SecretKey, VERIFYING_KEY_LEN as VK_LEN, parse_and_validate_header, verify_core_from_x, wipe_bytes};

/// Error returned by streaming signing (`SigningKey::sign_with` / `CompactSigningKey::sign_with_into`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignError<E> {
    /// The caller's message producer emitted different bytes on pass 2 than on pass 1.
    StreamChanged,
    /// The caller's message producer returned an error.
    Producer(E),
}

impl<E: fmt::Display> fmt::Display for SignError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StreamChanged => f.write_str("stream changed between signing passes"),
            Self::Producer(e) => write!(f, "message producer failed: {e}"),
        }
    }
}

impl<E: Error + 'static> Error for SignError<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Producer(e) => Some(e),
            Self::StreamChanged => None,
        }
    }
}

/// Single-owner pre-release verification gate shared by host `SigningKey` and `#![no_std]`
/// `CompactSigningKey`: checks optional `glitch-hardening` double-execution equality in constant
/// time, then runs mandatory `VerifyCore` from `x`, wiping output buffer(s) before panicking on
/// any fault.
pub(crate) fn finalize_and_verify_sig(sk: &SecretKey, vk: &[u8; VK_LEN], x: &[u8; 32], sig: &mut [u8], second: Option<&mut [u8]>) {
    #[cfg(feature = "glitch-hardening")]
    if let Some(other) = second {
        let equal = ct_eq_slice(sig, other);
        wipe_bytes(other);
        if !equal {
            wipe_bytes(sig);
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
    use super::{InvalidHostShape, Randomness, SEED_LEN, Shape, SignError, VK_LEN, VerifyingKey, finalize_and_verify_sig, parse_and_validate_header};
    use crate::content::{prepare_sign_slice, prepare_sign_stream};
    use crate::few_time::fors_sign_host;
    use crate::one_time::{TopCache, build_top_cache, sign_hypertree_host};
    use crate::params::{self, BASE_HEADER_LEN as HDR_LEN, FORS_SECTION_LEN, SALT_LEN, SecretKey, compute_vk, ensure_init, parse_selector};
    use core::error::Error;
    use core::fmt;

    /// Error returned by [`Signature::from_bytes`] when raw wire bytes fail Option 3 header or
    /// length validation.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct MalformedSignature;

    impl fmt::Display for MalformedSignature {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("malformed BLINCS signature header or length")
        }
    }

    impl Error for MalformedSignature {}

    /// A heap-owned BLINCS Option 3 + Design X wire signature (`5,972` B for canonical Volatile `[10, 10, 14]`).
    #[derive(Clone, PartialEq, Eq)]
    pub struct Signature(Box<[u8]>);

    impl Signature {
        /// Construct a `Signature` from raw wire bytes (validating its Option 3 header and exact length).
        pub fn from_bytes(bytes: &[u8]) -> Result<Self, MalformedSignature> {
            parse_and_validate_header(bytes).ok_or(MalformedSignature)?;
            Ok(Self(bytes.to_vec().into_boxed_slice()))
        }

        /// Borrow the raw wire bytes.
        #[inline]
        pub fn as_bytes(&self) -> &[u8] {
            &self.0
        }

        /// Consume the signature and return its owned wire bytes.
        #[inline]
        pub fn into_boxed_bytes(self) -> Box<[u8]> {
            self.0
        }

        /// Wire byte length of this signature.
        #[inline]
        pub fn len(&self) -> usize {
            self.0.len()
        }

        /// Always `false` for a valid BLINCS signature.
        #[inline]
        pub fn is_empty(&self) -> bool {
            self.0.is_empty()
        }

        /// Return the validated `Shape` carried in `sig[0..4]`.
        #[inline]
        pub fn shape(&self) -> Shape {
            Shape::from_bytes([self.0[0], self.0[1], self.0[2], self.0[3]]).expect("validated shape")
        }
    }

    impl AsRef<[u8]> for Signature {
        #[inline]
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }

    impl fmt::Debug for Signature {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "Signature({} B)", self.0.len())
        }
    }

    /// Host wide-SIMD **Volatile** BLINCS signing key (`32 B` `master_seed` + volatile-RAM `TopCache`).
    ///
    /// Strictly Volatile (`has_e_hi = false`, zero on-disk signing-state WAL). Default profile is
    /// [`Shape::VOLATILE_10_10_14`] (`[10, 10, 14]`, `5,972` B sig, `512 KiB` RAM cache).
    #[derive(Clone)]
    pub struct SigningKey {
        sk: SecretKey,
        vk: [u8; VK_LEN],
        top_cache: TopCache,
    }

    impl fmt::Debug for SigningKey {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("SigningKey").field("verifying_key", &self.verifying_key()).field("shape", &self.sk.shape()).finish_non_exhaustive()
        }
    }

    impl SigningKey {
        /// Generate a fresh canonical Volatile `[10, 10, 14]` signing key from `randomness`.
        pub fn generate(randomness: &Randomness) -> Self {
            Self::generate_with_shape(randomness, Shape::VOLATILE_10_10_14).expect("canonical Volatile shape is valid")
        }

        /// Generate a fresh Volatile signing key for any host-supported Volatile `shape`
        /// (`has_e_hi == false` and every layer height `h_l <= MAX_HOST_LAYER_HEIGHT`).
        pub fn generate_with_shape(randomness: &Randomness, shape: Shape) -> Result<Self, InvalidHostShape> {
            params::validate_host_shape(shape)?;
            let seed = randomness.draw_for_keygen();
            Self::from_seed_with_shape(&seed, shape)
        }

        /// Deterministically derive a canonical Volatile `[10, 10, 14]` keypair from `master_seed`.
        pub fn from_seed(master_seed: &[u8; SEED_LEN]) -> Self {
            Self::from_seed_with_shape(master_seed, Shape::VOLATILE_10_10_14).expect("canonical Volatile shape is valid")
        }

        /// Deterministically derive a Volatile keypair for any host-supported Volatile `shape`
        /// (`has_e_hi == false` and every layer height `h_l <= MAX_HOST_LAYER_HEIGHT`).
        pub fn from_seed_with_shape(master_seed: &[u8; SEED_LEN], shape: Shape) -> Result<Self, InvalidHostShape> {
            params::validate_host_shape(shape)?;
            ensure_init();
            let sk = SecretKey::derive(*master_seed, shape);
            let top_cache = build_top_cache(&sk);
            let root = top_cache.root();
            let vk = compute_vk(sk.public_seed(), &root, shape.to_bytes());
            Ok(Self { sk, vk, top_cache })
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

        /// The 24-byte verifying key.
        #[inline]
        pub const fn verifying_key(&self) -> VerifyingKey {
            VerifyingKey::from_bytes(self.vk)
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
        pub fn sign(&self, randomness: &Randomness, ctx: &[u8], message: &[u8]) -> Signature {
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
        ) -> Result<Signature, SignError<E>> {
            let opt_rand = randomness.draw();
            let (r, d_msg, x) = prepare_sign_stream(&self.sk, &self.vk, &opt_rand, ctx, feed)?;
            randomness.mix_entropy(&d_msg);
            Ok(self.assemble_and_verify(&r, &x))
        }

        /// Deterministic KAT-only signing helper with explicit `opt_rand` (do NOT use in production).
        pub fn sign_deterministic_kat(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> Signature {
            let (r, _d_msg, x) = prepare_sign_slice(&self.sk, &self.vk, opt_rand, ctx, message);
            self.assemble_and_verify(&r, &x)
        }

        fn assemble_and_verify(&self, r: &[u8; SALT_LEN], x: &[u8; 32]) -> Signature {
            let mut out = self.assemble_once(r, x);
            #[cfg(feature = "glitch-hardening")]
            let mut second = self.assemble_once(r, x);
            #[cfg(feature = "glitch-hardening")]
            let second_ref: Option<&mut [u8]> = Some(&mut second);
            #[cfg(not(feature = "glitch-hardening"))]
            let second_ref: Option<&mut [u8]> = None;
            finalize_and_verify_sig(&self.sk, &self.vk, x, &mut out, second_ref);
            Signature(out)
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
pub use host::{MalformedSignature, Signature, SigningKey};
