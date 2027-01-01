//! BLINCS — strictly Volatile stateless post-quantum digital signatures in Rust
//! (Option 3 + Design X, `SLINCS[BLAKE3]`).
//!
//! ## Contract
//!
//! - **Normative specification:** See `SPEC.md` at the repository root (two official `d = 2`
//!   profiles: Default `[10, 22]` / `4,916 B` sig / `284.9 M` cap / `256 KiB` frontier cache,
//!   Embedded `[9, 13]` / `4,756 B` sig / `278k` cap / `2 KiB` frontier cache, plus Expert Mode
//!   across `1 <= d <= 4, 8 <= H <= 46`; indivisible `36 B` Core Secret `shape4 || entropy` with
//!   two-step `master` KDF; pure-binary `24 B` [`VerifyingKey`]).
//! - **Explicit process initialization:** Call [`initialize`] once at process startup before
//!   invoking signing, keygen, verification, or `Randomness` APIs.
//! - **Explicit caller-controlled resources:** Host signing takes an explicit caller-owned
//!   `SigningWorkspace` (`544 KiB`, zero hidden `thread_local!`). Host keygen takes an explicit
//!   `workers: NonZeroUsize` thread budget (zero hidden thread spawning).
//! - **Crash-only fail-stop:** Every signature is verified by the pre-release `VerifyCore` gate
//!   (and 32-byte BLAKE3 digest double-execution comparison under `feature = "glitch-hardening"`)
//!   before release; integrity faults, OS CSPRNG errors, and post-`fork()` `Randomness` reuse
//!   abort immediately under `std` (`std::process::abort`) or panic into the target
//!   `#[panic_handler]` under `#![no_std]`.
//!
//! ```rust
//! use blincs::{CompactSigningKey, EMBEDDED_SIG_LEN, initialize};
//!
//! initialize();
//! let compact = CompactSigningKey::from_embedded_entropy(&[0x77u8; 32]);
//! let mut out = [0u8; EMBEDDED_SIG_LEN];
//! compact.sign_into(&[0x22u8; 32], b"demo", b"compact", &mut out);
//! assert!(compact.verifying_key().verify(b"demo", b"compact", &out).is_ok());
//! ```

#![cfg_attr(not(feature = "std"), no_std)]
#![deny(unsafe_code)]

mod backend;
mod compact;
mod content;
mod few_time;
mod one_time;
mod params;
#[cfg(feature = "std")]
mod randomness;

pub use blincs_verify::{
    DEFAULT_SIG_LEN, EMBEDDED_SIG_LEN, InvalidShape, InvalidVerifyingKey, MAX_CTX_LEN, MAX_SIG_LEN, Shape, SigSpan, VERIFYING_KEY_LEN, Verifier, VerifyError,
    VerifyingKey, initialize, verify_batch,
};
pub use compact::CompactSigningKey;
#[cfg(feature = "std")]
pub use params::SigningWorkspace;
pub use params::{COMPACT_CACHE_LEN, CORE_SECRET_LEN, ENTROPY_LEN, InvalidCache, InvalidCoreSecret, cache_len, pack_core_secret};
#[cfg(feature = "std")]
pub use randomness::Randomness;

use blincs_verify::__internal::reconstruct_root_from_x_with;
use core::error::Error;
use core::fmt;
#[cfg(feature = "std")]
use params::Blake3ServilBackend;
use params::{N, SignBackend, VERIFYING_KEY_LEN as VK_LEN, compute_vk_with, ct_eq_bytes, fail_stop, parse_and_validate_header};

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

/// Single-owner crash-only pre-release verification gate shared by host `SigningKey` and
/// `#![no_std]` `CompactSigningKey` across all wire-valid BLINCS Option 3 + Design X shapes
/// (`8 <= H <= 46`): checks optional `glitch-hardening` 32-byte digest equality in constant
/// time, parses & validates the header, reconstructs the root via `reconstruct_root_from_x_with`,
/// enforces C1 (`root == expected_root`) and `H_VK == vk` in constant time, and fail-stops
/// immediately on any fault.
pub(crate) fn finalize_and_verify_sig_with<B: SignBackend>(
    vk: &[u8; VK_LEN],
    expected_root: &[u8; N],
    x: &[u8; 32],
    sig: &[u8],
    glitch_pair: Option<(&[u8; 32], &[u8; 32])>,
) {
    if let Some((d1, d2)) = glitch_pair {
        if !ct_eq_bytes(d1, d2) {
            fail_stop!("BLINCS glitch-hardening double-sign digest mismatch");
        }
    }

    let ok = match parse_and_validate_header(sig) {
        Some(hdr) => {
            let root = reconstruct_root_from_x_with::<B>(&hdr, x, sig);
            let candidate_vk = compute_vk_with::<B>(&hdr.p, &root, hdr.shape.to_bytes());
            B::ct_eq_16(&root, expected_root) && B::ct_eq_24(&candidate_vk, vk)
        }
        None => false,
    };
    if !ok {
        fail_stop!("BLINCS pre-release VerifyCore check failed");
    }
}

#[cfg(feature = "std")]
mod host {
    use super::{
        Blake3ServilBackend, CORE_SECRET_LEN, InvalidCache, InvalidCoreSecret, Randomness, Shape, SignError, SigningWorkspace, VK_LEN, VerifyingKey,
        compute_vk_with, finalize_and_verify_sig_with, parse_and_validate_header,
    };
    use crate::content::{prepare_sign_slice_with, prepare_sign_stream};
    use crate::few_time::fors_sign_host;
    use crate::one_time::{TopCache, build_top_cache, sign_hypertree_host};
    #[cfg(feature = "glitch-hardening")]
    use crate::params::VerifyBackend;
    use crate::params::{BASE_HEADER_LEN as HDR_LEN, FORS_SECTION_LEN, SALT_LEN, SecretKey, parse_selector};
    use core::error::Error;
    use core::fmt;
    use core::num::NonZeroUsize;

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

    /// A heap-owned BLINCS Option 3 + Design X wire signature (`4,916` B for Default `[10, 22]`,
    /// `4,756` B for Embedded `[9, 13]`, or `shape.sig_len()` for any valid Expert shape).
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

    /// Host wide-SIMD BLINCS signing key supporting Official Default `[10, 22]`, Official
    /// Embedded `[9, 13]`, and any valid Expert [`Shape`] (`1 <= d <= 4, 8 <= H <= 46`),
    /// backed by an indivisible `36 B` Core Secret and a unified volatile-RAM `TopCache`
    /// (`256 KiB` frontier / `512 KiB` RAM for Default `[10, 22]`, `2 KiB` frontier / `4 KiB` RAM
    /// for Embedded `[9, 13]`, byte-identical to [`crate::CompactSigningKey`]).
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
        /// Generate a fresh signing key for `shape` (`Shape::DEFAULT`, `Shape::EMBEDDED`, or any
        /// validated Expert shape) from `randomness`, parallelizing top-tree construction across
        /// at most `workers` threads. Requires [`crate::initialize`] to have been called once.
        pub fn generate(randomness: &Randomness, shape: Shape, workers: NonZeroUsize) -> Self {
            let entropy = randomness.draw();
            let sk = SecretKey::from_parts_with::<Blake3ServilBackend>(shape, &entropy);
            let top_cache = build_top_cache(&sk, workers);
            let root = top_cache.root();
            let vk = compute_vk_with::<Blake3ServilBackend>(sk.public_seed(), &root, sk.shape().to_bytes());
            Self { sk, vk, top_cache }
        }

        /// Deterministically derive a signing key from an indivisible 36-byte Core Secret
        /// (`shape4(4) || entropy(32)`), parallelizing top-tree construction across at most
        /// `workers` threads. Requires [`crate::initialize`] to have been called once.
        pub fn from_core_secret(core_secret: &[u8; CORE_SECRET_LEN], workers: NonZeroUsize) -> Result<Self, InvalidCoreSecret> {
            let sk = SecretKey::derive_with::<Blake3ServilBackend>(*core_secret)?;
            let top_cache = build_top_cache(&sk, workers);
            let root = top_cache.root();
            let vk = compute_vk_with::<Blake3ServilBackend>(sk.public_seed(), &root, sk.shape().to_bytes());
            Ok(Self { sk, vk, top_cache })
        }

        /// Reconstruct a `SigningKey` from `(core_secret, verifying_key, cache_bytes)` in
        /// sub-millisecond time, enforcing exact cache length (`cache_len(shape)`) and
        /// constant-time root commitment `H_VK(P, root, shape4) == verifying_key`.
        /// Requires [`crate::initialize`] to have been called once.
        pub fn from_core_secret_and_cache(core_secret: &[u8; CORE_SECRET_LEN], verifying_key: VerifyingKey, cache_bytes: &[u8]) -> Result<Self, InvalidCache> {
            let sk = SecretKey::derive_with::<Blake3ServilBackend>(*core_secret).map_err(|_| InvalidCache)?;
            let top_cache = TopCache::from_frontier_bytes(&sk, verifying_key.as_bytes(), cache_bytes)?;
            Ok(Self { sk, vk: *verifying_key.as_bytes(), top_cache })
        }

        /// Borrow the indivisible 36-byte Core Secret (`shape4(4) || entropy(32)`).
        #[inline]
        pub fn core_secret(&self) -> &[u8; CORE_SECRET_LEN] {
            self.sk.core_secret()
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

        /// Export the non-secret top-tree frontier cache (`cache_len(self.shape())` bytes:
        /// `256 KiB` for Default `[10, 22]`, `2 KiB` for Embedded `[9, 13]`, byte-identical to
        /// [`crate::CompactSigningKey::cache_bytes`]) for instant verified reload via
        /// [`Self::from_core_secret_and_cache`].
        pub fn cache_bytes(&self) -> Box<[u8]> {
            self.top_cache.export_frontier()
        }

        /// Sign `(ctx, message)` using fresh hedged randomness from `randomness` and caller-owned
        /// `ws` (allocating only the returned signature; fail-closed on RNG or integrity fault).
        ///
        /// # Panics
        /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
        pub fn sign(&self, randomness: &Randomness, ws: &mut SigningWorkspace, ctx: &[u8], message: &[u8]) -> Signature {
            assert!(ctx.len() <= crate::MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
            let fresh_entropy = randomness.draw();
            let (r, d_msg, x) = prepare_sign_slice_with::<Blake3ServilBackend>(&self.sk, &self.vk, &fresh_entropy, ctx, message);
            randomness.mix_entropy(&d_msg);
            self.assemble_and_verify(ws, &r, &x)
        }

        /// Two-pass streaming sign over `(ctx, feed)` using fresh hedged randomness from
        /// `randomness` and caller-owned `ws`.
        ///
        /// # Panics
        /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
        pub fn sign_with<E>(
            &self,
            randomness: &Randomness,
            ws: &mut SigningWorkspace,
            ctx: &[u8],
            feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
        ) -> Result<Signature, SignError<E>> {
            assert!(ctx.len() <= crate::MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
            let fresh_entropy = randomness.draw();
            let (r, d_msg, x) = prepare_sign_stream(&self.sk, &self.vk, &fresh_entropy, ctx, feed)?;
            randomness.mix_entropy(&d_msg);
            Ok(self.assemble_and_verify(ws, &r, &x))
        }

        #[cfg(test)]
        pub(crate) fn corrupt_top_frontier_for_test(&mut self, sub_idx: usize) {
            self.top_cache.corrupt_frontier_for_test(sub_idx);
        }

        #[cfg(test)]
        pub(crate) fn sign_with_fixed_entropy_for_test(&self, ws: &mut SigningWorkspace, entropy: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> Signature {
            let (r, _d_msg, x) = prepare_sign_slice_with::<Blake3ServilBackend>(&self.sk, &self.vk, entropy, ctx, message);
            self.assemble_and_verify(ws, &r, &x)
        }

        #[cfg(test)]
        pub(crate) fn active_top_sub_idx_for_test(&self, entropy: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> usize {
            let (_r, _d_msg, x) = prepare_sign_slice_with::<Blake3ServilBackend>(&self.sk, &self.vk, entropy, ctx, message);
            let (_, j) = parse_selector(&x, self.sk.shape());
            let mut rem = j;
            let top_layer = self.sk.shape().layers() - 1;
            for l in 0..top_layer {
                rem >>= self.sk.shape().height(l);
            }
            (rem >> self.top_cache.p_cut()) as usize
        }

        fn assemble_and_verify(&self, ws: &mut SigningWorkspace, r: &[u8; SALT_LEN], x: &[u8; 32]) -> Signature {
            let mut out = vec![0u8; self.sk.shape().sig_len()].into_boxed_slice();
            self.assemble_once(ws, r, x, &mut out);
            #[cfg(feature = "glitch-hardening")]
            let d1 = Blake3ServilBackend::hash_d_msg_framed(self.sk.public_seed(), &[], &out);
            #[cfg(feature = "glitch-hardening")]
            out.fill(0);
            #[cfg(feature = "glitch-hardening")]
            self.assemble_once(ws, r, x, &mut out);
            #[cfg(feature = "glitch-hardening")]
            let d2 = Blake3ServilBackend::hash_d_msg_framed(self.sk.public_seed(), &[], &out);
            #[cfg(feature = "glitch-hardening")]
            let glitch_pair: Option<(&[u8; 32], &[u8; 32])> = Some((&d1, &d2));
            #[cfg(not(feature = "glitch-hardening"))]
            let glitch_pair: Option<(&[u8; 32], &[u8; 32])> = None;
            let root = self.top_cache.root();
            if !crate::ct_eq_bytes(&out[36..36 + SALT_LEN], r) {
                crate::fail_stop!("BLINCS pre-release salt mismatch");
            }
            finalize_and_verify_sig_with::<Blake3ServilBackend>(&self.vk, &root, x, &out, glitch_pair);
            Signature(out)
        }

        fn assemble_once(&self, ws: &mut SigningWorkspace, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8]) {
            let shape = self.sk.shape();
            out[0..4].copy_from_slice(&shape.to_bytes());
            out[4..36].copy_from_slice(self.sk.public_seed());
            out[36..68].copy_from_slice(r);

            let (fors_idx, j) = parse_selector(x, shape);
            let fors_root = fors_sign_host(ws, &self.sk, j, &fors_idx, &mut out[HDR_LEN..HDR_LEN + FORS_SECTION_LEN]);
            sign_hypertree_host(ws, &self.sk, &self.top_cache, j, fors_root, &mut out[HDR_LEN + FORS_SECTION_LEN..]);
        }
    }
}

#[cfg(feature = "std")]
pub use host::{MalformedSignature, Signature, SigningKey};

#[cfg(all(test, feature = "std"))]
mod host_fault_tests {
    use super::{Randomness, Shape, SigningKey, SigningWorkspace, initialize, pack_core_secret};
    use core::num::NonZeroUsize;

    const HOST_ABORT_ENV: &str = "BLINCS_TEST_HOST_ABORT_CHILD";

    #[test]
    #[ignore]
    fn child_host_frontier_fault_aborts() {
        if std::env::var_os(HOST_ABORT_ENV).is_none() {
            return;
        }
        initialize();
        // Shape [4, 15]: h_top = 15 -> p_cut = 6 (512 frontier roots), fast keygen (<15 ms).
        let shape = Shape::pack_const(&[4, 15]);
        let cs = pack_core_secret(shape, &[0x42u8; 32]);
        let entropy = [0x77u8; 32];
        let mut sk = SigningKey::from_core_secret(&cs, NonZeroUsize::MIN).unwrap();
        let mut ws = SigningWorkspace::new();
        let sub_idx = sk.active_top_sub_idx_for_test(&entropy, b"ctx", b"msg");
        sk.corrupt_top_frontier_for_test(sub_idx);
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = sk.sign_with_fixed_entropy_for_test(&mut ws, &entropy, b"ctx", b"msg");
        }));
    }

    #[test]
    fn host_top_cache_frontier_fault_aborts_without_unwinding() {
        let exe = std::env::current_exe().expect("test binary path");
        let output = std::process::Command::new(exe)
            .env(HOST_ABORT_ENV, "1")
            .args(["--exact", "host_fault_tests::child_host_frontier_fault_aborts", "--ignored", "--nocapture"])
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

    #[cfg(unix)]
    #[test]
    #[allow(unsafe_code)]
    fn unix_fork_reuse_of_randomness_aborts_child() {
        initialize();
        let dir = std::env::temp_dir().join(format!("blincs_fork_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let salt = dir.join("blincs.salt");
        Randomness::create(&salt).unwrap();
        let rng = Randomness::initialize(&salt).unwrap();

        unsafe extern "C" {
            fn fork() -> i32;
            fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
            fn _exit(code: i32) -> !;
        }
        // Sound: single-threaded child immediately calls `rng.draw()`, which detects
        // `getpid() != init_pid` and invokes `std::process::abort()` without touching parent I/O.
        let pid = unsafe { fork() };
        assert!(pid >= 0, "fork() failed");
        if pid == 0 {
            let _ = rng.draw();
            unsafe { _exit(0) };
        }
        let mut status: i32 = 0;
        let waited = unsafe { waitpid(pid, &mut status, 0) };
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(waited, pid);
        let sig = status & 0x7f;
        assert_eq!(sig, 6, "forked child reusing Randomness must terminate via SIGABRT (6), status={status:#x}");
    }
}
