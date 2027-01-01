use crate::params::{N, fail_stop};
use blake3_servil_core::{Mode, convenience};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::hash::{Hash, Hasher};
use std::io::{self, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Instant;

const SEED_FILE_LEN: usize = 32;

// Local host `Randomness` ratchet contexts (not part of the wire signature protocol).
const CTX_MIX: &str = "BLINCS 2026-12-08 randomness: mix";
const CTX_NEXT_SEED: &str = "BLINCS 2026-12-08 randomness: next seed";
const CTX_RUN_KEY: &str = "BLINCS 2026-12-08 randomness: key of this run";

const _: () = {
    const fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut i = 0;
        while i < a.len() {
            if a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        true
    }
    const fn has_blincs_prefix(s: &[u8]) -> bool {
        const PFX: &[u8] = b"BLINCS ";
        if s.len() < PFX.len() {
            return false;
        }
        let mut i = 0;
        while i < PFX.len() {
            if s[i] != PFX[i] {
                return false;
            }
            i += 1;
        }
        true
    }
    const CTXS: [&[u8]; 3] = [CTX_MIX.as_bytes(), CTX_NEXT_SEED.as_bytes(), CTX_RUN_KEY.as_bytes()];
    let mut i = 0;
    while i < CTXS.len() {
        assert!(has_blincs_prefix(CTXS[i]));
        let mut j = i + 1;
        while j < CTXS.len() {
            assert!(!eq_bytes(CTXS[i], CTXS[j]));
            j += 1;
        }
        i += 1;
    }
};

#[inline]
fn derive_key(context: &str, material: &[u8]) -> [u8; 32] {
    *convenience::hash_with(Mode::DeriveKey(context), material).as_bytes()
}

/// Fill 32 bytes from the OS cryptographic randomness source (`getrandom(2)` on Linux,
/// `getentropy(2)` on macOS, `BCryptGenRandom` on Windows). Fails on any error or incomplete fill.
#[allow(unsafe_code)]
fn read_os_randomness() -> io::Result<[u8; 32]> {
    let mut bytes = [0u8; 32];

    #[cfg(target_os = "linux")]
    {
        // Sound: standard Linux libc `getrandom(2)` signature (`ssize_t getrandom(void *, size_t, unsigned int)`).
        unsafe extern "C" {
            fn getrandom(buf: *mut u8, buflen: usize, flags: u32) -> isize;
        }
        let mut filled = 0usize;
        while filled < bytes.len() {
            let rem = bytes.len() - filled;
            // Sound: `bytes[filled..]` is valid writable memory of length `rem`; `flags = 0`
            // blocks only until the kernel CSPRNG is initialized.
            let n = unsafe { getrandom(bytes.as_mut_ptr().add(filled), rem, 0) };
            if n < 0 {
                let err = io::Error::last_os_error();
                if err.kind() == ErrorKind::Interrupted {
                    continue;
                }
                return Err(err);
            }
            let got = usize::try_from(n).expect("checked n >= 0");
            if got == 0 || got > rem {
                return Err(io::Error::other("OS getrandom(2) returned invalid byte count"));
            }
            filled += got;
        }
        Ok(bytes)
    }

    #[cfg(target_os = "macos")]
    {
        // Sound: standard macOS libSystem `getentropy(2)` signature (`int getentropy(void *, size_t)`).
        unsafe extern "C" {
            fn getentropy(buf: *mut u8, buflen: usize) -> i32;
        }
        // Sound: `bytes` is valid writable memory of length 32 (<= 256, the macOS `getentropy` limit).
        let rc = unsafe { getentropy(bytes.as_mut_ptr(), bytes.len()) };
        if rc != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(bytes)
    }

    #[cfg(target_os = "windows")]
    {
        #[link(name = "bcrypt")]
        unsafe extern "system" {
            fn BCryptGenRandom(h_algorithm: *mut core::ffi::c_void, pb_buffer: *mut u8, cb_buffer: u32, dw_flags: u32) -> i32;
        }
        const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 0x0000_0002;
        // Sound: `bytes` is valid writable memory of length 32; `h_algorithm = null` with
        // `BCRYPT_USE_SYSTEM_PREFERRED_RNG` draws from the Windows kernel CSPRNG.
        let status = unsafe { BCryptGenRandom(core::ptr::null_mut(), bytes.as_mut_ptr(), 32, BCRYPT_USE_SYSTEM_PREFERRED_RNG) };
        if status != 0 {
            return Err(io::Error::other(format!("Windows BCryptGenRandom failed with NTSTATUS 0x{:08x}", status as u32)));
        }
        Ok(bytes)
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        compile_error!(
            "blincs `std` requires Linux (`getrandom(2)`), macOS (`getentropy(2)`), or Windows (`BCryptGenRandom`); for bare-metal targets build with `default-features = false`"
        )
    }
}

/// Mix optional prior persisted salt, OS randomness, process ID, and monotonic clock bytes
/// directly into a stack BLAKE3 `DeriveKey(CTX_MIX)` hasher (zero heap allocations; the monotonic
/// clock timestamp is a local defense-in-depth hedge not required of external implementors).
fn mix_pool(prior_salt: Option<&[u8; SEED_FILE_LEN]>, system: &[u8; 32], pid: u32) -> [u8; 32] {
    struct Feed<'a> {
        h: &'a mut convenience::Hasher,
        wrote: usize,
    }
    impl Hasher for Feed<'_> {
        fn write(&mut self, bytes: &[u8]) {
            self.h.update(bytes);
            self.wrote += bytes.len();
        }
        fn finish(&self) -> u64 {
            0
        }
    }
    let mut h = convenience::Hasher::new(Mode::DeriveKey(CTX_MIX), None);
    match prior_salt {
        Some(salt) => {
            h.update(&[u8::try_from(SEED_FILE_LEN).unwrap()]);
            h.update(salt);
        }
        None => {
            h.update(&[0]);
        }
    }
    h.update(system);
    h.update(&pid.to_le_bytes());
    let mut feed = Feed { h: &mut h, wrote: 0 };
    Instant::now().hash(&mut feed);
    assert!(feed.wrote > 0, "monotonic clock yielded no bytes");
    *h.finalize().as_bytes()
}

fn expand_pool(pool: &[u8; 32]) -> ([u8; SEED_FILE_LEN], [u8; 32]) {
    (derive_key(CTX_NEXT_SEED, pool), derive_key(CTX_RUN_KEY, pool))
}

fn read_exact_seed(file: &mut impl Read) -> io::Result<[u8; SEED_FILE_LEN]> {
    let mut buf = [0u8; SEED_FILE_LEN + 1];
    let mut filled = 0usize;
    while filled < buf.len() {
        match file.read(&mut buf[filled..]) {
            Ok(0) => break,
            Ok(n) => {
                assert!(n <= buf.len() - filled);
                filled += n;
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    if filled != SEED_FILE_LEN {
        return Err(io::Error::new(ErrorKind::InvalidData, "BLINCS randomness state file must be exactly 32 bytes"));
    }
    Ok(buf[..SEED_FILE_LEN].try_into().unwrap())
}

#[cfg(unix)]
mod unix_abi {
    #[cfg(target_os = "macos")]
    pub const O_NOFOLLOW: i32 = 0x0100;
    #[cfg(target_os = "macos")]
    pub const O_NONBLOCK: i32 = 0x0004;
    #[cfg(target_os = "macos")]
    pub const ELOOP: i32 = 62;

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "riscv64")))]
    pub const O_NOFOLLOW: i32 = 0o0040_0000;
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    pub const O_NOFOLLOW: i32 = 0o0010_0000;
    #[cfg(target_os = "linux")]
    pub const O_NONBLOCK: i32 = 0o0000_4000;
    #[cfg(target_os = "linux")]
    pub const ELOOP: i32 = 40;

    #[cfg(not(any(target_os = "macos", all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")))))]
    compile_error!("blincs `std` requires Linux (`x86_64`/`aarch64`/`riscv64`), macOS, or Windows; use `default-features = false` for `#![no_std]`");
}

#[cfg(unix)]
fn open_private_regular_file(path: &Path) -> io::Result<(File, u32)> {
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
    use unix_abi::{ELOOP, O_NOFOLLOW, O_NONBLOCK};
    let file = OpenOptions::new().read(true).custom_flags(O_NOFOLLOW | O_NONBLOCK).open(path).map_err(|e| {
        if e.raw_os_error() == Some(ELOOP) { io::Error::new(ErrorKind::InvalidInput, "BLINCS randomness state path must not be a symlink") } else { e }
    })?;
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(io::Error::new(ErrorKind::InvalidInput, "BLINCS randomness state path must be a regular file"));
    }
    if meta.nlink() != 1 {
        return Err(io::Error::new(ErrorKind::PermissionDenied, "BLINCS randomness state file must not have extra hard links"));
    }
    if meta.permissions().mode() & 0o077 != 0 {
        return Err(io::Error::new(ErrorKind::PermissionDenied, "BLINCS randomness state file must have no group or world permission bits"));
    }
    Ok((file, meta.uid()))
}

#[cfg(any(target_os = "windows", test))]
#[cfg_attr(not(windows), allow(dead_code))]
pub(crate) fn windows_file_attrs_reject_reparse(attrs: u32) -> io::Result<()> {
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0000_0400;
    if attrs & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        return Err(io::Error::new(ErrorKind::InvalidInput, "BLINCS randomness state path must not be a symlink"));
    }
    Ok(())
}

#[cfg(target_os = "windows")]
fn open_private_regular_file(path: &Path) -> io::Result<(File, u32)> {
    use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
    let file = OpenOptions::new().read(true).custom_flags(FILE_FLAG_OPEN_REPARSE_POINT).open(path)?;
    let meta = file.metadata()?;
    windows_file_attrs_reject_reparse(meta.file_attributes())?;
    if !meta.file_type().is_file() {
        return Err(io::Error::new(ErrorKind::InvalidInput, "BLINCS randomness state path must be a regular file"));
    }
    Ok((file, 0))
}

fn parent_dir(path: &Path) -> io::Result<&Path> {
    let Some(parent) = path.parent() else {
        return Err(io::Error::new(ErrorKind::InvalidInput, "BLINCS randomness state path has no parent directory"));
    };
    Ok(if parent.as_os_str().is_empty() { Path::new(".") } else { parent })
}

fn temp_sibling_path(path: &Path) -> io::Result<PathBuf> {
    let parent = parent_dir(path)?;
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("blincs-salt");
    let os_rand = read_os_randomness()?;
    let mut suffix = String::with_capacity(2 * N);
    for &b in &os_rand[..N] {
        use std::fmt::Write;
        write!(&mut suffix, "{b:02x}").unwrap();
    }
    Ok(parent.join(format!(".{name}.{suffix}.tmp")))
}

fn write_temp_seed(tmp: &Path, seed: &[u8; SEED_FILE_LEN], expected_uid: Option<u32>) -> io::Result<()> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut f = opts.open(tmp)?;
    let res = (|| -> io::Result<()> {
        #[cfg(unix)]
        if let Some(uid) = expected_uid {
            use std::os::unix::fs::MetadataExt;
            if f.metadata()?.uid() != uid {
                return Err(io::Error::new(ErrorKind::PermissionDenied, "BLINCS randomness state file must be owned by the signer user"));
            }
        }
        #[cfg(not(unix))]
        let _ = expected_uid;
        f.write_all(seed)?;
        f.sync_all()
    })();
    if let Err(e) = res {
        drop(f);
        let _ = fs::remove_file(tmp);
        return Err(e);
    }
    Ok(())
}

fn sync_parent_dir(path: &Path) -> io::Result<()> {
    #[cfg(unix)]
    File::open(parent_dir(path)?)?.sync_all()?;
    #[cfg(not(unix))]
    let _ = path;
    Ok(())
}

fn create_seed_file(path: &Path, seed: &[u8; SEED_FILE_LEN]) -> io::Result<()> {
    let tmp = temp_sibling_path(path)?;
    write_temp_seed(&tmp, seed, None)?;
    if let Err(e) = fs::hard_link(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    if let Err(e) = fs::remove_file(&tmp) {
        let _ = fs::remove_file(path);
        return Err(e);
    }
    sync_parent_dir(path)
}

fn replace_seed_file(path: &Path, seed: &[u8; SEED_FILE_LEN], prior_uid: u32) -> io::Result<()> {
    let tmp = temp_sibling_path(path)?;
    write_temp_seed(&tmp, seed, Some(prior_uid))?;
    if let Err(e) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    sync_parent_dir(path)
}

struct RatchetState {
    key: [u8; 32],
    count: u64,
}

/// Thread-safe (`Send + Sync`) per-process signer randomness handle backed by a private 32-byte
/// state file (`0600` on Unix).
///
/// Provision the state file once with [`Randomness::create`], then call [`Randomness::initialize`]
/// on every process startup (which reads the file, mixes in fresh OS randomness, and atomically
/// replaces the file with a new 32-byte successor). One `Randomness` handle can be shared across
/// threads via `Arc` or `&`. Requires [`crate::initialize`] to have been called once in this process.
///
/// On every draw, `blincs` verifies that the process ID has not changed since initialization
/// (aborting fail-closed if a forked child attempts to reuse a parent handle), draws 32 fresh
/// bytes from the OS CSPRNG (aborting fail-closed on any OS error), and advances a fast-key-erasure
/// BLAKE3 keyed-XOF ratchet (overwriting the in-memory key on every draw for forward secrecy).
/// Re-initialize via [`Randomness::initialize`] in child processes after `fork()` or after
/// restoring a VM snapshot.
///
/// # Why `Randomness` hedges the platform CSPRNG (design rationale)
///
/// Relying solely on the platform CSPRNG is simpler, yet weakly dominated in logical terms and
/// empirically unsafe in historical terms:
///
/// - **Weak dominance (and honest limits):** Mixing the platform CSPRNG with an in-process BLAKE3
///   ratchet and a persistent seed file (`blincs.salt`) can rescue a signer when the platform
///   CSPRNG fails, stalls, starts under-seeded at boot, or repeats after a VM snapshot rollback,
///   while a stale, copied, or exposed `blincs.salt` file cannot degrade a working platform CSPRNG
///   (keyed BLAKE3 derivation preserves full 256-bit OS entropy). `blincs.salt` is therefore a pure
///   entropy hedge, separate from signing-state tracking: restoring or reusing it alongside a
///   healthy OS CSPRNG causes no key compromise. Two honest limits remain: (1) if both the OS RNG
///   and the persisted state file (or process memory) are simultaneously compromised, no software
///   hedge can manufacture fresh entropy; and (2) if a VM snapshot rolls back *both* RAM and disk
///   together while the OS RNG replays identically, external entropy is required.
/// - **Historical & empirical evidence:** Platform CSPRNG failures recur across real deployments:
///   - Ristenpart & Yilek (NDSS 2010), *"When Good Randomness Goes Bad: Virtual Machine Reset
///     Vulnerabilities and Hedging Deployed Cryptography"* — demonstrates VM snapshot resets repeat
///     OS PRNG state and formalizes hedged randomness mixing auxiliary/persistent state.
///   - Heninger, Durumeric, Wustrow & Halderman (USENIX Security 2012), *"Mining Your Ps and Qs:
///     Detection of Widespread Weak Keys in Network Devices"* — empirical Internet-wide survey
///     showing boot-time OS entropy starvation produces duplicate and factorable TLS/SSH keys.
///   - Lenstra, Hughes, Augier, Bos, Kleinjung & Wachter (CRYPTO 2012), *"Public Keys"*, and
///     Bernstein, Chang, Cheng, Chou, Heninger, Lange & van Someren (2013), *"Factoring RSA Keys
///     from Certified Smart Cards: Coppersmith in the Wild"* — independent empirical evidence of
///     repeated and weak deployed hardware/OS RNGs.
///   - The NIST SP 800-90 `Dual_EC_DRBG` backdoor (Shumow & Ferguson, CRYPTO 2007 rump session;
///     Checkoway et al., USENIX Security 2014, *"On the Practical Exploitability of Dual EC in TLS
///     Implementations"*; Checkoway et al., ACM CCS 2016, *"A Systematic Analysis of the Juniper
///     Dual EC Incident"*, DOI `10.1145/2976749.2978395`): shipped as default in RSA BSAFE for
///     nearly a decade and exploited in Juniper ScreenOS (`CVE-2015-7756`).
///   - Single-source RNG catastrophes including the Debian OpenSSL PRNG bug (`CVE-2008-0166`) and
///     Android `SecureRandom` ECDSA nonce reuse (2013).
///
/// Bare-metal callers with a dedicated hardware TRNG supply per-signature TRNG entropy directly
/// through [`crate::CompactSigningKey::sign_into`].
pub struct Randomness {
    init_pid: u32,
    state: Mutex<RatchetState>,
}

impl fmt::Debug for Randomness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Randomness { .. }")
    }
}

impl Randomness {
    /// Create a new 32-byte randomness state file at `path` (`0600` on Unix, inherited ACLs on Windows).
    ///
    /// Requires [`crate::initialize`] to have been called once in this process. Store state files inside
    /// a private, non-world-writable directory owned by the signer user. Fails with `AlreadyExists` if
    /// `path` already exists, never overwriting an existing state file or unrelated path.
    pub fn create(path: impl AsRef<Path>) -> io::Result<()> {
        let path = path.as_ref();
        let pool = mix_pool(None, &read_os_randomness()?, std::process::id());
        let next_seed = derive_key(CTX_NEXT_SEED, &pool);
        create_seed_file(path, &next_seed)
    }

    /// Read the existing 32-byte state file at `path`, mix it with OS randomness, PID, and monotonic
    /// clock, and atomically rotate `path` to a fresh 32-byte successor. Requires [`crate::initialize`]
    /// to have been called once in this process.
    ///
    /// Only a regular file of exactly 32 bytes is accepted. Unix rejects symlinks (`O_NOFOLLOW`),
    /// extra hard links (`st_nlink != 1`), cross-user ownership (`st_uid` mismatch), and group/world
    /// permissions, and syncs the parent directory. Windows rejects reparse points; callers must
    /// ensure private directory ACLs (no parent-directory sync guarantee on Windows).
    pub fn initialize(path: impl AsRef<Path>) -> io::Result<Self> {
        let path = path.as_ref();
        let (mut f, prior_uid) = open_private_regular_file(path)?;
        let prior = read_exact_seed(&mut f)?;
        drop(f);

        let init_pid = std::process::id();
        let pool = mix_pool(Some(&prior), &read_os_randomness()?, init_pid);
        let (next_seed, key) = expand_pool(&pool);
        replace_seed_file(path, &next_seed, prior_uid)?;

        Ok(Self { init_pid, state: Mutex::new(RatchetState { key, count: 0 }) })
    }

    /// Draw 32 fresh bytes by mixing fresh OS cryptographic randomness and the monotonic counter
    /// into the fast-key-erasure BLAKE3 keyed-XOF ratchet (overwriting `key` with the first 32
    /// output bytes for forward secrecy and returning the remaining 32 bytes). Fail-stops
    /// immediately if the PID changed (post-`fork()` reuse) or if the OS CSPRNG returns an error.
    pub(crate) fn draw(&self) -> [u8; 32] {
        if std::process::id() != self.init_pid {
            fail_stop!("BLINCS Randomness used after fork() without re-initialization");
        }
        let Ok(os_bytes) = read_os_randomness() else {
            fail_stop!("BLINCS OS cryptographic randomness failed");
        };
        let mut st = self.state.lock().unwrap_or_else(|_| fail_stop!("BLINCS randomness state poisoned"));
        let counter = st.count;
        st.count = st.count.checked_add(1).unwrap_or_else(|| fail_stop!("BLINCS randomness draw counter exhausted"));

        let mut input = [0u8; 40];
        input[..32].copy_from_slice(&os_bytes);
        input[32..40].copy_from_slice(&counter.to_le_bytes());

        let mut xof_buf = [0u8; 64];
        convenience::hash_xof(Mode::Keyed(&st.key), &input).fill(&mut xof_buf);
        st.key.copy_from_slice(&xof_buf[..32]);
        let mut out = [0u8; 32];
        out.copy_from_slice(&xof_buf[32..64]);
        out
    }

    /// Local defense-in-depth hedge: mix a 32-byte message-derived digest (e.g., `D_msg` from a
    /// signing call) into the fast-key-erasure ratchet key. Under the keyed-BLAKE3 PRF assumption,
    /// public or predictable messages are not relied upon as an entropy source, while confidential
    /// or unpredictable signed messages can contribute additional uncertainty even if the OS CSPRNG
    /// is compromised. This is a local implementation hedge, never required of external implementors.
    pub(crate) fn mix_entropy(&self, extra: &[u8; 32]) {
        if std::process::id() != self.init_pid {
            fail_stop!("BLINCS Randomness used after fork() without re-initialization");
        }
        let mut st = self.state.lock().unwrap_or_else(|_| fail_stop!("BLINCS randomness state poisoned"));
        let counter = st.count;
        st.count = st.count.checked_add(1).unwrap_or_else(|| fail_stop!("BLINCS randomness draw counter exhausted"));

        let mut input = [0u8; 40];
        input[..32].copy_from_slice(extra);
        input[32..40].copy_from_slice(&counter.to_le_bytes());

        st.key = *convenience::hash_with(Mode::Keyed(&st.key), &input).as_bytes();
    }
}
