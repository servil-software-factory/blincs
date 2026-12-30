//! BLINCS — strictly Volatile stateless post-quantum digital signatures in Rust
//! (Option 3 + Design X, `SLINCS[BLAKE3]`) with generic weighted-threshold quorum and batch
//! verification ([`quorum`]).
//!
//! **Scope:** Strictly Volatile-side signer (zero on-disk signing-state WAL),
//! paired with the unified standalone `#![no_std]` `#![forbid(unsafe_code)]` verifier
//! [`blincs_verify`] that verifies all valid Option 3 + Design X wire signatures across
//! `8 <= H <= 46`.
//!
//! - **Verifying key ([`VerifyingKey`]):** 24 raw bytes
//!   (`BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`).
//! - **Indivisible 36-byte Core Secret ([`CORE_SECRET_LEN`]):** `shape4(4) || entropy(32)`
//!   derived via the two-step isolated `master` KDF (`0xE:5 -> 0xE:4/1/0`).
//! - **Two official `d = 2` profiles (+ Expert Mode across `1 <= d <= 4, 8 <= H <= 46`):**
//!   - **Default (`Shape::DEFAULT` = `[10, 22]`):** `4,916`-byte signature, `403` Verify calls,
//!     `284.9 M`-signature 128-bit cap, `512 KiB` RAM top-tree cache (`256 KiB` serialized frontier).
//!   - **Embedded (`Shape::EMBEDDED` = `[9, 13]`):** `4,756`-byte signature, `393` Verify calls,
//!     `278k`-signature 128-bit cap, `4 KiB` RAM / `2 KiB` Flash (`CompactSigningKey`, `#![no_std]`).
//! - **Weighted quorum & batch verification ([`quorum`]):** Exact `u128` threshold verification
//!   (`StrictTwoThirds`, `AtLeastTwoThirds`, `StrictMajority`, `AtLeast(NonZeroU128)`) with upfront
//!   `O(1)` pre-screening, descending-weight scheduling, and dual-direction short-circuiting.
//!
//! # Contract
//!
//! - **Fail-closed verification:** [`VerifyingKey::verify`] and [`blincs_verify`] allocate zero
//!   heap memory and return `Err(VerifyError)` on every malformed or invalid input (`ctx.len() <= 255`).
//! - **Crash-only signing self-check:** Every signing entry point runs mandatory pre-release
//!   `VerifyCore` before returning a signature, terminating immediately with zero fail-stop I/O on
//!   any internal mismatch (`std::process::abort()` under `std`, trapping panic under `#![no_std]`).
//!   Streaming `sign_with` returns `Err(SignError::StreamChanged)` if the stream changes between
//!   passes; cumulative inputs above `u64::MAX` bytes panic immediately.
//! - **Caller obligations & full contract:** Call [`initialize`] once at process startup before
//!   signing, key generation, or `Randomness` operations. Authenticate [`VerifyingKey`] out-of-band,
//!   stay within your profile's 128-bit stateless cap (`284.9 M` signatures for Default `[10, 22]`,
//!   `278k` for Embedded `[9, 13]`, or the corresponding FORS occupancy cap for Expert shapes),
//!   keep `blincs.salt` private (or pass fresh 32-byte TRNG bytes to [`CompactSigningKey`]), and
//!   build production signers with `panic = "abort"`. Only pass trusted operator-generated Core
//!   Secrets to `SigningKey::from_core_secret` (large Expert layer heights carry high compute
//!   cost). Full operator obligations live in `SECURITY.md` in the repository root.
//! - **Internal details:** Private helper modules, rebuildable cache representations, and human
//!   error prose are internal implementation details and not part of the compatibility contract.
//!
//! ```rust
//! use blincs::{CompactSigningKey, EMBEDDED_SIG_LEN};
//!
//! blincs::initialize();
//! // Zero-allocation `#![no_std]` CompactSigningKey (Official Embedded `[9, 13]`):
//! let compact = CompactSigningKey::from_embedded_entropy(&[0x77u8; 32]);
//! let mut out = [0u8; EMBEDDED_SIG_LEN];
//! compact.sign_into(&[0x22u8; 32], b"demo", b"compact", &mut out);
//! assert!(compact.verifying_key().verify(b"demo", b"compact", &out).is_ok());
//! ```
//!
//! **RustCrypto `signature` traits:** Enabled unconditionally under the default `std` feature:
//! `VerifyingKey` implements `signature::Verifier<Signature>` and `Signature` implements
//! `signature::SignatureEncoding`. The trait path verifies with the empty context (`ctx = b""`).
//! `blincs::StreamVerifier` is the streaming verifier struct; `signature::Verifier` is the trait.
//! Method-call syntax on a `VerifyingKey` value selects the inherent 3-argument `verify`. Generic
//! code bound on `V: signature::Verifier<S>` calls the trait method, and concrete code selects it
//! with `signature::Verifier::verify(&vk, message, &sig)`.
//!
//! ```rust
//! # #[cfg(feature = "std")]
//! # {
//! use signature::{SignatureEncoding, Verifier};
//!
//! fn check_and_decode<V, S>(vk: &V, message: &[u8], sig: &S) -> Result<S, signature::Error>
//! where
//!     V: Verifier<S>,
//!     S: SignatureEncoding,
//! {
//!     vk.verify(message, sig)?;
//!     S::try_from(sig.to_bytes().as_ref()).map_err(|_| signature::Error::new())
//! }
//! # fn with_blincs_types(vk: &blincs::VerifyingKey, sig: &blincs::Signature) -> Result<blincs::Signature, signature::Error> {
//! #     check_and_decode(vk, b"hello, world", sig)
//! # }
//! # }
//! ```

#![cfg_attr(not(feature = "std"), no_std)]

mod compact;
mod content;
mod few_time;
mod one_time;
mod params;
#[cfg(feature = "std")]
mod randomness;

pub use blincs_verify::{
    DEFAULT_SIG_LEN, EMBEDDED_SIG_LEN, InvalidShape, InvalidVerifyingKey, MAX_CTX_LEN, MAX_SIG_LEN, SALT_LEN, Shape, VERIFYING_KEY_LEN,
    Verifier as StreamVerifier, VerifyError, VerifyingKey, quorum,
};
pub use compact::CompactSigningKey;
#[cfg(feature = "std")]
pub use one_time::SigningWorkspace;
#[cfg(feature = "std")]
pub use params::host_cache_len;
pub use params::{COMPACT_CACHE_LEN, CORE_SECRET_LEN, ENTROPY_LEN, InvalidCache, InvalidCoreSecret, pack_core_secret};
#[cfg(feature = "std")]
pub use randomness::Randomness;

/// Run the `blake3-servil-core` startup self-test and CPU SIMD feature detection
/// (`AVX-512` / `AVX2` / `NEON` / `SME2` / `RVV`).
///
/// Call once at process startup before any signing, key generation, or `Randomness` operation
/// (omitting it panics fail-closed on the first BLAKE3 call). Safe to call multiple times or
/// concurrently.
#[inline]
pub fn initialize() {
    blake3_servil_core::initialize();
}

use core::error::Error;
use core::fmt;
#[cfg(feature = "glitch-hardening")]
use params::ct_eq_slice;
use params::{BASE_HEADER_LEN, FORS_K, SecretKey, VERIFYING_KEY_LEN as VK_LEN, fail_stop, parse_and_validate_header, parse_selector, verify_core_from_x};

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

/// Single-owner signing orchestration and pre-release verification gate shared by host
/// `SigningKey` and `#![no_std]` `CompactSigningKey`.
///
/// Writes the 68-byte header (`shape4 || P || R`), parses `(fors_idx, j)`, runs `sign_body` into
/// the signature body (running a second independent execution into `second_buf` and comparing in
/// constant time when `glitch-hardening` is enabled), and runs mandatory pre-release `VerifyCore`
/// from `x`, aborting immediately on any detected fault.
pub(crate) fn assemble_and_verify_sig(
    sk: &SecretKey,
    vk: &[u8; VK_LEN],
    r: &[u8; SALT_LEN],
    x: &[u8; 32],
    out: &mut [u8],
    second_buf: &mut [u8],
    mut sign_body: impl FnMut(&[u16; FORS_K], u64, &mut [u8]),
) {
    let shape = sk.shape();
    assert_eq!(out.len(), shape.sig_len());
    let mut write_once = |buf: &mut [u8]| {
        let (fors_idx, j) = parse_selector(x, shape);
        buf[0..4].copy_from_slice(&shape.to_bytes());
        buf[4..36].copy_from_slice(sk.public_seed());
        buf[36..68].copy_from_slice(r);
        sign_body(&fors_idx, j, &mut buf[BASE_HEADER_LEN..]);
    };
    write_once(out);
    #[cfg(feature = "glitch-hardening")]
    {
        assert_eq!(second_buf.len(), out.len());
        write_once(second_buf);
        if !ct_eq_slice(out, second_buf) {
            fail_stop();
        }
    }
    #[cfg(not(feature = "glitch-hardening"))]
    let _ = second_buf;
    let ok = parse_and_validate_header(out).is_some_and(|hdr| verify_core_from_x(&sk.pub_on_core(), vk, &hdr, x, out));
    if !ok {
        fail_stop();
    }
}

#[cfg(feature = "std")]
mod host {
    use super::{
        CORE_SECRET_LEN, InvalidCache, InvalidCoreSecret, Randomness, Shape, SignError, VK_LEN, VerifyError, VerifyingKey, assemble_and_verify_sig,
        pack_core_secret, parse_and_validate_header,
    };
    use crate::content::{prepare_sign_slice, prepare_sign_stream};
    use crate::few_time::fors_sign_host;
    use crate::one_time::{SigningWorkspace, TopCache, build_top_cache, sign_hypertree_host};
    #[cfg(feature = "glitch-hardening")]
    use crate::params::MAX_SIG_LEN;
    use crate::params::{FORS_SECTION_LEN, SALT_LEN, SecretKey, compute_vk};
    use core::fmt;

    /// A validated heap-owned BLINCS wire signature (`4,916` B for Default `[10, 22]`,
    /// `4,756` B for Embedded `[9, 13]`, or `shape.sig_len()` for any valid Expert shape).
    #[derive(Clone, PartialEq, Eq)]
    pub struct Signature(Box<[u8]>);

    impl Signature {
        /// Construct a `Signature` from raw wire bytes (validating its Option 3 `shape4` header
        /// and exact byte length).
        pub fn from_bytes(bytes: &[u8]) -> Result<Self, VerifyError> {
            let _hdr = parse_and_validate_header(bytes).ok_or(VerifyError::InvalidHeader)?;
            Ok(Self(bytes.to_vec().into_boxed_slice()))
        }

        /// Borrow the raw wire signature bytes.
        #[inline]
        pub fn as_bytes(&self) -> &[u8] {
            &self.0
        }

        /// The validated Option 3 hypertree [`Shape`] encoded in this signature's header.
        #[inline]
        pub fn shape(&self) -> Shape {
            Shape::from_bytes([self.0[0], self.0[1], self.0[2], self.0[3]]).expect("validated signature header")
        }
    }

    impl AsRef<[u8]> for Signature {
        #[inline]
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }

    impl TryFrom<&[u8]> for Signature {
        type Error = VerifyError;

        #[inline]
        fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
            Self::from_bytes(bytes)
        }
    }

    /// Return the wire signature as heap bytes (zero copy).
    impl From<Signature> for Box<[u8]> {
        #[inline]
        fn from(sig: Signature) -> Self {
            sig.0
        }
    }

    /// RustCrypto `signature::SignatureEncoding` for a validated BLINCS wire signature.
    /// `to_bytes` returns a heap copy.
    impl signature::SignatureEncoding for Signature {
        type Repr = Box<[u8]>;

        #[inline]
        fn encoded_len(&self) -> usize {
            self.0.len()
        }
    }

    /// RustCrypto `signature::Verifier` over an in-memory message with the **empty context**: it
    /// returns `Ok(())` exactly when `VerifyingKey::verify(b"", msg, sig.as_bytes())` returns
    /// `Ok(())`. A signature made with a different context fails here. Supports every valid
    /// Option 3 [`Shape`] (`Default`, `Embedded`, and `Expert`).
    impl signature::Verifier<Signature> for VerifyingKey {
        fn verify(&self, msg: &[u8], sig: &Signature) -> Result<(), signature::Error> {
            VerifyingKey::verify(self, b"", msg, sig.as_bytes()).map_err(|_| signature::Error::new())
        }
    }

    impl fmt::Debug for Signature {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "Signature({} B)", self.0.len())
        }
    }

    /// Host wide-SIMD BLINCS signing key supporting Official Default `[10, 22]`, Official
    /// Embedded `[9, 13]`, and any valid Expert [`Shape`] (`1 <= d <= 4, 8 <= H <= 46`),
    /// backed by an indivisible `36 B` Core Secret and a bounded `<= 512 KiB` RAM `TopCache`.
    #[derive(Clone)]
    pub struct SigningKey {
        sk: SecretKey,
        vk: [u8; VK_LEN],
        top_cache: TopCache,
    }

    impl fmt::Debug for SigningKey {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("SigningKey").field("shape", &self.sk.shape()).field("verifying_key", &self.verifying_key()).finish_non_exhaustive()
        }
    }

    impl SigningKey {
        /// Generate a fresh Official Default `[10, 22]` signing key from `randomness`.
        ///
        /// Requires [`crate::initialize`] to have been called once in this process.
        pub fn generate(randomness: &Randomness) -> Self {
            Self::generate_with_shape(randomness, Shape::DEFAULT)
        }

        /// Generate a fresh Official Embedded `[9, 13]` signing key from `randomness`.
        ///
        /// Requires [`crate::initialize`] to have been called once in this process.
        pub fn generate_embedded(randomness: &Randomness) -> Self {
            Self::generate_with_shape(randomness, Shape::EMBEDDED)
        }

        /// Generate a fresh signing key for any validated Option 3 [`Shape`] (Expert Mode).
        ///
        /// Callers selecting non-official shapes are responsible for choosing computationally
        /// practical layer heights (e.g., `h_top <= 24`, lower `h_l <= 16`) and enforcing the
        /// resulting total-height `H` FORS occupancy cap (`284.9 M` at `H = 32`, `1.14 B` at
        /// `H = 34`, `278k` at `H = 22`, `4,348` at `H = 16`, `272` at `H = 12`).
        ///
        /// Requires [`crate::initialize`] to have been called once in this process.
        pub fn generate_with_shape(randomness: &Randomness, shape: Shape) -> Self {
            let entropy = randomness.draw();
            let core_secret = pack_core_secret(shape, &entropy);
            Self::from_core_secret(&core_secret).expect("validated Shape produces valid core_secret")
        }

        /// Deterministically derive a signing key from an indivisible 36-byte Core Secret
        /// (`shape4(4) || entropy(32)`), supporting Default `[10, 22]`, Embedded `[9, 13]`,
        /// and every valid Expert [`Shape`] without probing.
        ///
        /// Only call with trusted operator-owned Core Secrets: valid Expert shapes with large
        /// `h_top` (up to `40`) perform `2^h_top` WOTS key generations.
        ///
        /// Requires [`crate::initialize`] to have been called once in this process.
        pub fn from_core_secret(core_secret: &[u8; CORE_SECRET_LEN]) -> Result<Self, InvalidCoreSecret> {
            let sk = SecretKey::derive(*core_secret)?;
            let top_cache = build_top_cache(&sk);
            let root = top_cache.root();
            let vk = compute_vk(sk.public_seed(), &root, sk.shape().to_bytes());
            Ok(Self { sk, vk, top_cache })
        }

        /// Reconstruct a `SigningKey` from `(core_secret, verifying_key, cache_bytes)` in
        /// sub-millisecond time, enforcing exact cache length (`host_cache_len(shape)`) and
        /// constant-time root commitment `H_VK(P, root, shape4) == verifying_key`.
        pub fn from_core_secret_and_cache(core_secret: &[u8; CORE_SECRET_LEN], verifying_key: VerifyingKey, cache_bytes: &[u8]) -> Result<Self, InvalidCache> {
            let sk = SecretKey::derive(*core_secret).map_err(|_| InvalidCache)?;
            let top_cache = TopCache::from_frontier_bytes(&sk, verifying_key.as_bytes(), cache_bytes)?;
            Ok(Self { sk, vk: *verifying_key.as_bytes(), top_cache })
        }

        /// Borrow the indivisible 36-byte Core Secret (`shape4(4) || entropy(32)`).
        #[inline]
        pub fn core_secret(&self) -> &[u8; CORE_SECRET_LEN] {
            self.sk.core_secret()
        }

        /// The validated Option 3 hypertree [`Shape`] bound to this key.
        #[inline]
        pub const fn shape(&self) -> Shape {
            self.sk.shape()
        }

        /// The 24-byte verifying key.
        #[inline]
        pub const fn verifying_key(&self) -> VerifyingKey {
            VerifyingKey::from_bytes(self.vk)
        }

        /// Export the non-secret top-tree frontier cache (`host_cache_len(self.shape())` bytes:
        /// `256 KiB` for Default `[10, 22]`, `128 KiB` for host Embedded `[9, 13]`) for instant
        /// verified reload via [`Self::from_core_secret_and_cache`].
        pub fn cache_bytes(&self) -> Box<[u8]> {
            self.top_cache.export_frontier()
        }

        /// Sign `(ctx, message)` using caller-owned `workspace` and fresh hedged randomness from
        /// `randomness` (fail-closed on RNG error).
        ///
        /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
        pub fn sign(&self, workspace: &mut SigningWorkspace, randomness: &Randomness, ctx: &[u8], message: &[u8]) -> Signature {
            let opt_rand = randomness.draw();
            let prep = prepare_sign_slice(&self.sk, &self.vk, &opt_rand, ctx, message);
            randomness.mix_entropy(&prep.d_msg);
            self.assemble_and_verify(workspace, &prep.r, &prep.x)
        }

        /// Two-pass streaming sign over `(ctx, feed)` using caller-owned `workspace` and fresh
        /// hedged randomness from `randomness`.
        ///
        /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
        pub fn sign_with<E>(
            &self,
            workspace: &mut SigningWorkspace,
            randomness: &Randomness,
            ctx: &[u8],
            feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
        ) -> Result<Signature, SignError<E>> {
            let opt_rand = randomness.draw();
            let prep = prepare_sign_stream(&self.sk, &self.vk, &opt_rand, ctx, feed)?;
            randomness.mix_entropy(&prep.d_msg);
            Ok(self.assemble_and_verify(workspace, &prep.r, &prep.x))
        }

        /// Crate-local deterministic KAT signing helper with explicit `opt_rand` (never exposed publicly).
        #[cfg(test)]
        pub(crate) fn sign_deterministic_kat(&self, workspace: &mut SigningWorkspace, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> Signature {
            let prep = prepare_sign_slice(&self.sk, &self.vk, opt_rand, ctx, message);
            self.assemble_and_verify(workspace, &prep.r, &prep.x)
        }

        #[cfg(test)]
        pub(crate) fn corrupt_top_frontier_for_test(&mut self, sub_idx: usize) {
            self.top_cache.corrupt_frontier_for_test(sub_idx);
        }

        #[cfg(test)]
        pub(crate) fn active_top_sub_idx_for_test(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> usize {
            let prep = prepare_sign_slice(&self.sk, &self.vk, opt_rand, ctx, message);
            let (_, j) = crate::params::parse_selector(&prep.x, self.sk.shape());
            let mut rem = j;
            let top_layer = self.sk.shape().layers() - 1;
            for l in 0..top_layer {
                rem >>= self.sk.shape().height(l);
            }
            (rem >> self.top_cache.p_cut()) as usize
        }

        fn assemble_and_verify(&self, sc: &mut SigningWorkspace, r: &[u8; SALT_LEN], x: &[u8; 32]) -> Signature {
            let sig_len = self.sk.shape().sig_len();
            let mut out = vec![0u8; sig_len].into_boxed_slice();
            #[cfg(feature = "glitch-hardening")]
            let mut second_arr = [0u8; MAX_SIG_LEN];
            #[cfg(feature = "glitch-hardening")]
            let second_opt: &mut [u8] = &mut second_arr[..sig_len];
            #[cfg(not(feature = "glitch-hardening"))]
            let second_opt: &mut [u8] = &mut [];

            assemble_and_verify_sig(&self.sk, &self.vk, r, x, &mut out, second_opt, |fors_idx, j, body| {
                let (fors_out, ht_out) = body.split_at_mut(FORS_SECTION_LEN);
                let fors_root = fors_sign_host(sc, &self.sk, j, fors_idx, fors_out);
                sign_hypertree_host(sc, &self.sk, &self.top_cache, j, fors_root, ht_out);
            });
            Signature(out)
        }
    }
}

#[cfg(feature = "std")]
pub use host::{Signature, SigningKey};

#[cfg(all(test, feature = "std"))]
mod kat_tests {
    use super::{CORE_SECRET_LEN, DEFAULT_SIG_LEN, EMBEDDED_SIG_LEN, Shape, Signature, SigningKey, SigningWorkspace, VerifyingKey, initialize};

    fn from_hex(s: &str) -> Vec<u8> {
        assert_eq!(s.len() % 2, 0);
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
    }

    #[test]
    fn host_signing_key_reproduces_all_canonical_kats_byte_for_byte() {
        let raw = include_str!("../test_vectors/blincs_opt3_designx_kat.json");
        initialize();
        let mut ws = SigningWorkspace::new();
        let mut count = 0usize;
        for line in raw.lines().map(str::trim).filter(|l| l.starts_with('{')) {
            let field = |k: &str| -> String {
                let pat = format!("\"{k}\":\"");
                let start = line.find(&pat).unwrap() + pat.len();
                let end = line[start..].find('"').unwrap() + start;
                line[start..end].to_string()
            };
            let name = field("name");
            let core_secret: [u8; CORE_SECRET_LEN] = from_hex(&field("core_secret")).try_into().unwrap();
            let opt_rand: [u8; 32] = from_hex(&field("opt_rand")).try_into().unwrap();
            let ctx = from_hex(&field("ctx"));
            let msg = from_hex(&field("msg"));
            let vk_bytes: [u8; 24] = from_hex(&field("vk")).try_into().unwrap();
            let want_sig = from_hex(&field("sig"));

            let sk = SigningKey::from_core_secret(&core_secret).unwrap();
            let vk = VerifyingKey::from_bytes(vk_bytes);
            assert_eq!(sk.verifying_key(), vk, "VK mismatch on {name}");
            let sig = sk.sign_deterministic_kat(&mut ws, &opt_rand, &ctx, &msg);
            if sk.shape() == Shape::DEFAULT {
                assert_eq!(sig.as_bytes().len(), DEFAULT_SIG_LEN);
            } else if sk.shape() == Shape::EMBEDDED {
                assert_eq!(sig.as_bytes().len(), EMBEDDED_SIG_LEN);
            }
            assert_eq!(sig.shape(), sk.shape());
            assert_eq!(sig.as_ref(), sig.as_bytes());
            assert_eq!(Signature::try_from(sig.as_bytes()).unwrap(), sig);
            vk.verify(&ctx, &msg, sig.as_bytes()).unwrap();
            assert_eq!(sig.as_bytes(), want_sig.as_slice(), "host SigningKey KAT mismatch on {name}");
            count += 1;
        }
        assert_eq!(count, 6);
    }

    const HOST_ABORT_ENV: &str = "BLINCS_TEST_HOST_ABORT_CHILD";

    #[test]
    #[ignore]
    fn child_host_frontier_fault_aborts() {
        if std::env::var_os(HOST_ABORT_ENV).is_none() {
            return;
        }
        initialize();
        // Shape [4, 15]: h_top = 15 -> p_cut = 1 (16,384 frontier roots), fast keygen (<15 ms).
        let shape = Shape::pack_const(&[4, 15]);
        let cs = crate::pack_core_secret(shape, &[0x42u8; 32]);
        let opt_rand = [0x77u8; 32];
        let mut sk = SigningKey::from_core_secret(&cs).unwrap();
        let mut ws = SigningWorkspace::new();
        // Corrupt ONLY the active subtree's own frontier slot (leaving its sibling auth node intact)
        // so VerifyCore alone would succeed and only the explicit host frontier check triggers SIGABRT.
        let sub_idx = sk.active_top_sub_idx_for_test(&opt_rand, b"ctx", b"msg");
        sk.corrupt_top_frontier_for_test(sub_idx);
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = sk.sign_deterministic_kat(&mut ws, &opt_rand, b"ctx", b"msg");
        }));
    }

    #[test]
    fn host_top_cache_frontier_fault_aborts_without_unwinding() {
        let exe = std::env::current_exe().expect("test binary path");
        let output = std::process::Command::new(exe)
            .env(HOST_ABORT_ENV, "1")
            .args(["--exact", "kat_tests::child_host_frontier_fault_aborts", "--ignored", "--nocapture"])
            .output()
            .expect("spawn fail-stop child");
        assert!(!output.status.success(), "host frontier fault must abort rather than unwind");
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(output.status.signal(), Some(6), "expected SIGABRT (6), got {:?}", output.status);
        }
        assert!(output.stderr.is_empty(), "crash-only fail-stop must perform zero stderr I/O");
    }
}
