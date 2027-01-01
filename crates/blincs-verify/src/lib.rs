//! Standalone `#![no_std]`, `#![forbid(unsafe_code)]`, zero-allocation, zero-lookup-table verifier
//! for **BLINCS v1** (Option 3 + Design X) signatures.
//!
//! ## Contract
//!
//! - **Startup initialization:** Call [`initialize`] once per process before calling any
//!   verification entry point (`VerifyingKey::verify`, `VerifyingKey::verifier`, or
//!   [`verify_batch`]). Uninitialized calls fail-stop via `blake3-servil-core`.
//! - **Fail-closed verification:** Every malformed header, context exceeding `255` bytes
//!   (`MAX_CTX_LEN`), or invalid signature across all valid Option 3 geometries
//!   (`1 <= d <= 4`, `1 <= h_l <= 40`, `8 <= H <= 46`, fixed `68`-byte wire header) returns
//!   `Err(VerifyError)` (or `false` in `out_valid[i]` for [`verify_batch`]).
//! - **Resource guarantees:** Strictly `#![forbid(unsafe_code)]`, zero heap allocations,
//!   zero threads, and `0 B` static lookup tables.
//! - **Caller obligations:** Authenticate every 24-byte [`VerifyingKey`] out-of-band before
//!   verifying against it. See `SPEC.md` for the normative BLINCS v1 wire specification and
//!   `SECURITY.md` for operator obligations.
//! - **What stays internal:** Pre-1.0 APIs may evolve between minor releases; `__internal` and
//!   diagnostic error display strings are internal implementation details.
//!
//! ```rust
//! use blincs_verify::{SigSpan, VERIFYING_KEY_LEN, VerifyingKey, initialize, verify_batch};
//!
//! initialize();
//! let vk = VerifyingKey::from_bytes([0u8; VERIFYING_KEY_LEN]);
//! assert_eq!(vk.as_bytes().len(), VERIFYING_KEY_LEN);
//! assert!(vk.verify(b"ctx", b"msg", &[0u8; 16]).is_err());
//!
//! let keys = [vk];
//! let spans = [SigSpan { offset: 0, len: 16 }];
//! let mut out = [true; 1];
//! verify_batch(&keys, &spans, &[0u8; 16], b"ctx", b"msg", &mut out);
//! assert!(!out[0]);
//! ```

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

mod backend;
mod coding;
mod shape;
mod verified_path;

use core::fmt;

pub use backend::initialize;
pub use shape::{DEFAULT_SIG_LEN, EMBEDDED_SIG_LEN, InvalidShape, MAX_CTX_LEN, MAX_SIG_LEN, Shape, VERIFYING_KEY_LEN};
pub use verified_path::SigSpan;

/// Error returned when decoding a byte slice whose length is not 24 bytes (`VERIFYING_KEY_LEN`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidVerifyingKey;

impl fmt::Display for InvalidVerifyingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("invalid BLINCS verifying key (expected 24 bytes)")
    }
}

impl core::error::Error for InvalidVerifyingKey {}

/// Error returned when BLINCS signature verification fails (always fail-closed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// Context length exceeded `255` bytes.
    ContextTooLong,
    /// Signature header (`shape4` or byte length) is malformed.
    InvalidHeader,
    /// Reconstructed verifying-key commitment `H_VK` did not match `VerifyingKey`.
    InvalidSignature,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ContextTooLong => f.write_str("BLINCS context length exceeds 255 bytes"),
            Self::InvalidHeader => f.write_str("malformed BLINCS signature header or length"),
            Self::InvalidSignature => f.write_str("BLINCS signature verification failed"),
        }
    }
}

impl core::error::Error for VerifyError {}

/// A 24-byte BLINCS verifying key (`H_VK = BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VerifyingKey([u8; VERIFYING_KEY_LEN]);

impl VerifyingKey {
    /// Construct a `VerifyingKey` from its 24 raw commitment bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; VERIFYING_KEY_LEN]) -> Self {
        Self(bytes)
    }

    /// Borrow the 24 raw commitment bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; VERIFYING_KEY_LEN] {
        &self.0
    }

    /// Verify a BLINCS wire signature over `(ctx, message)` in one pass (zero heap allocation).
    pub fn verify(&self, ctx: &[u8], message: &[u8], signature: &[u8]) -> Result<(), VerifyError> {
        verified_path::verify_with_backend::<backend::Blake3ServilBackend>(&self.0, ctx, message, signature)
    }

    /// Begin streaming verification over `(ctx, message)` without buffering `message`.
    /// Validates `ctx.len() <= 255` and the full signature header upfront before hashing any bytes.
    #[inline(always)]
    pub fn verifier<'a>(&self, ctx: &[u8], signature: &'a [u8]) -> Result<Verifier<'a>, VerifyError> {
        match verified_path::VerifierState::<backend::ServilStreamHasher>::new_with::<backend::Blake3ServilBackend>(&self.0, ctx, signature) {
            Ok(state) => Ok(Verifier { state, signature }),
            Err(e) => Err(e),
        }
    }
}

impl AsRef<[u8]> for VerifyingKey {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl TryFrom<&[u8]> for VerifyingKey {
    type Error = InvalidVerifyingKey;

    #[inline]
    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        let arr: [u8; VERIFYING_KEY_LEN] = bytes.try_into().map_err(|_| InvalidVerifyingKey)?;
        Ok(Self(arr))
    }
}

/// Zero-allocation streaming verifier initialized by [`VerifyingKey::verifier`].
pub struct Verifier<'a> {
    state: verified_path::VerifierState<backend::ServilStreamHasher>,
    signature: &'a [u8],
}

impl<'a> Verifier<'a> {
    /// Feed the next slice of message bytes into `H_MSG`.
    #[inline]
    pub fn update(&mut self, chunk: &[u8]) {
        self.state.update(chunk);
    }

    /// Finalize `H_MSG` and run constant-time `VerifyCore` (`H_VK` check).
    #[inline(always)]
    pub fn verify(self) -> Result<(), VerifyError> {
        self.state.verify_with::<backend::Blake3ServilBackend>(self.signature)
    }
}

#[cfg(feature = "std")]
impl std::io::Write for Verifier<'_> {
    #[inline]
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.update(buf);
        Ok(buf.len())
    }

    #[inline]
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Verify a flat batch of BLINCS signatures over `(ctx, message)`, writing per-signature validity
/// into `out_valid[i]` (`true` iff `spans[i]` is in-bounds of `sig_blob` and `keys[i]` verifies
/// that signature under `(ctx, message)`) and returning the number of valid signatures.
///
/// Fails closed (zeroing every slot of `out_valid` and returning `0`) if `ctx.len() > MAX_CTX_LEN`
/// or if `keys.len()`, `spans.len()`, and `out_valid.len()` do not all match.
pub fn verify_batch(keys: &[VerifyingKey], spans: &[SigSpan], sig_blob: &[u8], ctx: &[u8], message: &[u8], out_valid: &mut [bool]) -> usize {
    verified_path::verify_batch_with::<backend::Blake3ServilBackend>(keys, spans, sig_blob, ctx, message, out_valid)
}

/// Internal protocol building blocks shared exclusively with the companion `blincs` signer crate.
#[doc(hidden)]
pub mod __internal {
    pub use crate::backend::{Blake3ServilBackend, ServilStreamHasher, StreamHasher, VerifyBackend, hash_framed};
    pub use crate::coding::{parse_selector, wots_mt_unrank};
    pub use crate::shape::{
        BASE_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, FORS_T, KEY_LEN, MAX_HT_LAYERS, MAX_LAYER_HEIGHT, MAX_TOTAL_HEIGHT, MIN_TOTAL_HEIGHT, N, SALT_LEN,
        T_H_SALT_IN, T_H_SALT_OUT, T_MASTER, T_PK_SEED, T_SK_PRF, T_SK_TREE, WOTS_LAYER_LEN, WOTS_LEN, WOTS_STEPS, WOTS_VERIFY_SUM, WOTS_W, t_fors_leaf,
        t_fors_node, t_fors_prf, t_ht_node, t_wots_chain, t_wots_fold, t_wots_prf,
    };
    pub use crate::verified_path::{
        ParsedHeader, compute_vk_with, derive_k_msg_with, derive_x_with, fold11_with, hash_d_msg_framed_with, parse_and_validate_header, quadfold64_with,
        reconstruct_root_from_x_with, verify_batch_with, verify_parsed_from_d_msg_with, verify_parsed_with, verify_with_backend, walk_ht_path_with,
    };
}
