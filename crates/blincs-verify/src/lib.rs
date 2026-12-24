//! Standalone `#![no_std]`, `#![forbid(unsafe_code)]`, zero-allocation, zero-table verifier
//! for BLINCS (Option 3 + SME2-Contiguous Design X) signatures, plus Crosslink weighted PoS
//! multisig quorum verification ([`crosslink`]).
//!
//! - **Verifying key ([`SignetId`]):** 24 bytes (`BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`),
//!   with canonical 39-character lowercase unpadded RFC 4648 Base32 encoding.
//! - **Unified wire verifier:** verifies every valid Option 3 + Design X signature across
//!   `1 <= d <= 4`, `1 <= h_l <= 40`, `8 <= H <= 46` (both `has_e_hi = 0` Volatile shapes such as
//!   `[10, 10, 14]` at `5,972 B` / `515` Verify calls and `has_e_hi = 1` / `H <= 46` shapes),
//!   with staged upfront header validation before hashing the message.
//! - **Context framing:** explicit `0..=255`-byte `ctx` framed as `0x00 || u8(|ctx|) || ctx || M`.
//!
//! ```rust
//! use blincs_verify::crosslink::{QuorumRule, ValidatorKey, ValidatorSig, verify_quorum_no_alloc};
//! use blincs_verify::SignetId;
//!
//! let id = SignetId::from_base32("uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra").unwrap();
//! assert_eq!(&id.to_base32_bytes(), b"uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra");
//! assert!(id.verify(b"ctx", b"msg", &[0u8; 16]).is_err());
//!
//! let vals = [ValidatorKey::new(id, 100)];
//! let subs = [ValidatorSig { validator_index: 0, sig: &[0u8; 16] }];
//! let mut seen = [false; 1];
//! let out = verify_quorum_no_alloc(&vals, &subs, b"ctx", b"msg", QuorumRule::StrictTwoThirds, &mut seen);
//! assert!(!out.accepted);
//! ```

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

mod coding;
pub mod crosslink;
mod shape;
mod verify_core;

use blake3_servil_core::Mode;
use blake3_servil_core::convenience::Hasher;
use blake3_servil_core::throughput::TreeHasher;
use core::fmt;

pub use shape::{
    BASE_HEADER_LEN, EXT_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, FORS_T, InvalidShape, KEY_LEN, MAX_CTX_LEN, MAX_HT_LAYERS, MAX_LAYER_HEIGHT,
    MAX_TOTAL_HEIGHT, MIN_TOTAL_HEIGHT, N, SALT_LEN, SIGNET_ID_BASE32_LEN, SIGNET_ID_LEN, Shape, VOLATILE_SIG_LEN, WOTS_LAYER_LEN, WOTS_LEN, WOTS_STEPS,
    WOTS_VERIFY_SUM, WOTS_W,
};

/// Canonical BLINCS suite name.
pub const SUITE_NAME: &str = "BLINCS";

/// Error returned when decoding an invalid 24-byte `SignetId` or 39-char Base32 string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidSignetId;

impl fmt::Display for InvalidSignetId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("invalid BLINCS SignetId (expected 24 bytes or 39-char lowercase Base32)")
    }
}

impl core::error::Error for InvalidSignetId {}

/// Error returned when BLINCS signature verification fails (always fail-closed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// Context length exceeded `255` bytes.
    ContextTooLong,
    /// Signature header (`shape4`, `e_hi`, or byte length) is malformed.
    InvalidHeader,
    /// Reconstructed verifying-key commitment `H_VK` did not match `SignetId`.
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
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct SignetId([u8; SIGNET_ID_LEN]);

impl SignetId {
    /// Construct a `SignetId` from its 24 raw commitment bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; SIGNET_ID_LEN]) -> Self {
        Self(bytes)
    }

    /// Borrow the 24 raw commitment bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; SIGNET_ID_LEN] {
        &self.0
    }

    /// Encode as canonical 39-character lowercase unpadded RFC 4648 Base32 ASCII bytes.
    #[inline]
    pub fn to_base32_bytes(&self) -> [u8; SIGNET_ID_BASE32_LEN] {
        coding::encode_base32_24(&self.0)
    }

    /// Decode a strict 39-character lowercase unpadded RFC 4648 Base32 string.
    #[inline]
    pub fn from_base32(s: &str) -> Result<Self, InvalidSignetId> {
        coding::decode_base32_24(s).map(Self).ok_or(InvalidSignetId)
    }

    /// Verify a BLINCS wire signature over `(ctx, message)` in one pass (zero heap allocation).
    pub fn verify(&self, ctx: &[u8], message: &[u8], signature: &[u8]) -> Result<(), VerifyError> {
        if ctx.len() > MAX_CTX_LEN {
            return Err(VerifyError::ContextTooLong);
        }
        let hdr = verify_core::parse_and_validate_header(ctx, signature).ok_or(VerifyError::InvalidHeader)?;
        verify_core::ensure_init();
        let pub_th = TreeHasher::new(Mode::Keyed(&hdr.p)).on_this_core();
        let k_msg = verify_core::derive_k_msg(&pub_th, &self.0, &hdr);
        let d_msg = verify_core::hash_d_msg_slice(&k_msg, ctx, message);
        let x = verify_core::derive_x(&pub_th, &d_msg, &hdr.r);
        if verify_core::verify_core_from_x(&pub_th, &self.0, &hdr, &x, signature) { Ok(()) } else { Err(VerifyError::InvalidSignature) }
    }

    /// Begin streaming verification over `(ctx, message)` without buffering `message`.
    /// Validates `ctx.len() <= 255` and the full signature header upfront before hashing any bytes.
    pub fn verifier<'a>(&self, ctx: &[u8], signature: &'a [u8]) -> Result<Sink<'a>, VerifyError> {
        if ctx.len() > MAX_CTX_LEN {
            return Err(VerifyError::ContextTooLong);
        }
        let hdr = verify_core::parse_and_validate_header(ctx, signature).ok_or(VerifyError::InvalidHeader)?;
        verify_core::ensure_init();
        let pub_th = TreeHasher::new(Mode::Keyed(&hdr.p)).on_this_core();
        let k_msg = verify_core::derive_k_msg(&pub_th, &self.0, &hdr);
        let mut hasher = Hasher::new(Mode::Keyed(&k_msg), None);
        hasher.update(&[0x00, ctx.len() as u8]);
        hasher.update(ctx);
        Ok(Sink { vk: self.0, hdr, pub_th, hasher, signature })
    }
}

impl fmt::Debug for SignetId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let b32 = self.to_base32_bytes();
        let s = core::str::from_utf8(&b32).unwrap_or("<b32>");
        write!(f, "SignetId({s})")
    }
}

impl fmt::Display for SignetId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let b32 = self.to_base32_bytes();
        let s = core::str::from_utf8(&b32).unwrap_or("<b32>");
        f.write_str(s)
    }
}

/// Zero-allocation streaming verifier initialized by [`SignetId::verifier`].
pub struct Sink<'a> {
    vk: [u8; SIGNET_ID_LEN],
    hdr: verify_core::ParsedHeader,
    pub_th: TreeHasher,
    hasher: Hasher,
    signature: &'a [u8],
}

impl<'a> Sink<'a> {
    /// Feed the next slice of message bytes into `H_MSG`.
    #[inline]
    pub fn update(&mut self, chunk: &[u8]) {
        self.hasher.update(chunk);
    }

    /// Finalize `H_MSG` and run constant-time `VerifyCore` (`H_VK` check).
    pub fn verify(self) -> Result<(), VerifyError> {
        let d_msg = *self.hasher.finalize().as_bytes();
        let x = verify_core::derive_x(&self.pub_th, &d_msg, &self.hdr.r);
        if verify_core::verify_core_from_x(&self.pub_th, &self.vk, &self.hdr, &x, self.signature) { Ok(()) } else { Err(VerifyError::InvalidSignature) }
    }
}

#[cfg(feature = "std")]
impl std::io::Write for Sink<'_> {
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

/// Internal protocol building blocks shared exclusively with the companion `blincs` signer crate.
#[doc(hidden)]
pub mod __internal {
    pub use crate::coding::{parse_selector, wots_mt_buckets, wots_mt_unrank};
    pub use crate::shape::{
        M40, T_H_MSG_X, T_H_SALT_IN, T_H_SALT_OUT, T_K_MSG, T_PK_SEED, T_SK_PRF, T_SK_TREE, VK_DOMAIN_PREFIX, hi6, t_fors, t_fors_fold, t_fors_leaf,
        t_fors_node, t_fors_prf, t_ht_node, t_kdf, t_wots_chain, t_wots_fold, t_wots_prf,
    };
    pub use crate::verify_core::{
        ParsedHeader, build_vk_block, compress_at_16, compute_vk, ct_eq_16, ct_eq_24, ct_eq_32, derive_k_msg, derive_x, ensure_init, fold11, hash_d_msg_slice,
        parse_and_validate_header, quadfold64, reconstruct_root_from_x, verify_core_from_x,
    };
}
