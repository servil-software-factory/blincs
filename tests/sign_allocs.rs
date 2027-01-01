//! Steady-state heap allocation checks for host `SigningKey` and `verify_batch`.
//!
//! Uses a test-only counting `#[global_allocator]` to prove that with a caller-owned
//! `SigningWorkspace`, steady-state signing performs zero internal scratch allocations
//! (allocating only the returned `Signature` buffer, even when `glitch-hardening` is enabled)
//! and `verify_batch` allocates nothing.
#![cfg(feature = "std")]
#![allow(unsafe_code)]

use blincs::{Shape, SigSpan, SigningKey, SigningWorkspace, pack_core_secret, verify_batch};
use core::num::NonZeroUsize;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

struct CountingAlloc;

static COUNTING: AtomicBool = AtomicBool::new(false);
static ALLOCS: AtomicUsize = AtomicUsize::new(0);

// Sound: delegates every allocation call directly to `std::alloc::System`.
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOCS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOCS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOCS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.realloc(ptr, layout, new_size) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

fn count_allocs<R>(f: impl FnOnce() -> R) -> (usize, R) {
    ALLOCS.store(0, Ordering::SeqCst);
    COUNTING.store(true, Ordering::SeqCst);
    let out = f();
    COUNTING.store(false, Ordering::SeqCst);
    (ALLOCS.load(Ordering::SeqCst), out)
}

#[test]
fn steady_state_host_sign_and_verify_batch_allocate_no_internal_scratch() {
    blincs::initialize();
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let salt_path = std::env::temp_dir().join(format!("blincs-alloc-test-{}-{nonce}.salt", std::process::id()));
    blincs::Randomness::create(&salt_path).unwrap();
    let rng = blincs::Randomness::initialize(&salt_path).unwrap();
    let _ = std::fs::remove_file(&salt_path);

    let workers = std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN);
    let sk = SigningKey::from_core_secret(&pack_core_secret(Shape::DEFAULT, &[0x33u8; 32]), workers).unwrap();
    let mut ws = SigningWorkspace::new();
    let vk = sk.verifying_key();
    let ctx = b"alloc-check";
    let msg = b"steady state zero scratch heap churn";

    // Prime `Randomness`'s `std::sync::Mutex` once (on macOS `os_unfair_lock` is lazily boxed on
    // the first `.lock()`). Steady-state signing with a caller-owned `SigningWorkspace` must then
    // allocate only the returned `Signature(Box<[u8]>)` across Default and Embedded profiles.
    let warm = sk.sign(&rng, &mut ws, ctx, msg);
    assert!(vk.verify(ctx, msg, warm.as_bytes()).is_ok());

    let (sign_allocs, sig) = count_allocs(|| sk.sign(&rng, &mut ws, ctx, msg));
    assert_eq!(sign_allocs, 1, "steady-state Default sign must allocate only the returned Signature");
    assert!(vk.verify(ctx, msg, sig.as_bytes()).is_ok());

    // `verify_batch` across 20 signatures must allocate zero heap memory.
    let keys = [vk; 20];
    let spans = [SigSpan::new(0, sig.len()); 20];
    let mut verdicts = [false; 20];
    let (verify_allocs, count) = count_allocs(|| verify_batch(&keys, &spans, sig.as_bytes(), ctx, msg, &mut verdicts));
    assert_eq!(count, 20);
    assert!(verdicts.iter().all(|&v| v));
    assert_eq!(verify_allocs, 0, "verify_batch must perform zero heap allocations");

    let sk2 = SigningKey::from_core_secret(&pack_core_secret(Shape::EMBEDDED, &[0x44u8; 32]), workers).unwrap();
    let vk2 = sk2.verifying_key();
    let (emb_sign_allocs, sig2) = count_allocs(|| sk2.sign(&rng, &mut ws, ctx, msg));
    assert_eq!(emb_sign_allocs, 1, "steady-state Embedded sign must allocate only the returned Signature");

    let mut blob = Vec::with_capacity(sig.len() + sig2.len());
    blob.extend_from_slice(sig.as_bytes());
    let off2 = blob.len();
    blob.extend_from_slice(sig2.as_bytes());
    let mut keys_mix = [vk; 20];
    let mut spans_mix = [SigSpan::new(0, sig.len()); 20];
    for i in 0..20 {
        if i % 2 == 1 {
            keys_mix[i] = vk2;
            spans_mix[i] = SigSpan::new(off2, sig2.len());
        }
    }
    let (interleaved_allocs, count2) = count_allocs(|| verify_batch(&keys_mix, &spans_mix, &blob, ctx, msg, &mut verdicts));
    assert_eq!(count2, 20);
    assert!(verdicts.iter().all(|&v| v));
    assert_eq!(interleaved_allocs, 0, "mixed-key verify_batch must perform zero heap allocations");
}
