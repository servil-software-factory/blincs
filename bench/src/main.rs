//! Unified 3-regime BLINCS (Option 3 + Design X) performance benchmark using `bench-hashes`'
//! `clocks` crate:
//!   1. `cold`      — Cold startup / one-shot CLI (fresh child processes: OS exec + `initialize()` + op)
//!   2. `warm-idle` — Warm-idle / cold-cache (`clocks::measure_after_gaps_prepared` with `Gap::Busy`
//!                    64 MiB D-cache + 1 MiB I-cache eviction and `Gap::Idle` 25 ms sleep gaps)
//!   3. `hot`       — Hot back-to-back steady-state throughput & latency (`clocks::measure`)
//!
//! Usage: `cargo run --release --manifest-path bench/Cargo.toml -- [--regime all|cold|warm-idle|hot] [--json]`

use blincs::{
    CompactSigningKey, EMBEDDED_SIG_LEN, ENTROPY_LEN, Randomness, Shape, SigSpan, SigningKey, SigningWorkspace, VerifyingKey, initialize, pack_core_secret,
    verify_batch,
};
use core::num::NonZeroUsize;
use std::fs;
use std::hint::black_box;
use std::io::{self, Cursor};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

struct Summary {
    calls: u64,
    wall_ns: u64,
    cycles: u64,
    instructions: u64,
    have_counts: bool,
    mhz: u64,
    e_pct: u64,
}

fn summarize(batches: &[clocks::Batch]) -> Summary {
    let (mut calls, mut wall_ns, mut cycles, mut instructions, mut have_counts) = (0u64, 0u64, 0u64, 0u64, false);
    let mut total_counts = clocks::Counts::default();
    for b in batches {
        calls += b.calls;
        wall_ns += b.wall_ns;
        if let Some(c) = b.counts {
            have_counts = true;
            cycles += c.p.cycles + c.e.cycles;
            instructions += c.p.instructions + c.e.instructions;
            total_counts = total_counts.plus(c);
        }
    }
    let mhz = if have_counts && (total_counts.p.time_ns + total_counts.e.time_ns) > 0 { total_counts.mhz() } else { 0 };
    let e_pct = if have_counts && cycles > 0 { total_counts.e_percent() } else { 0 };
    Summary { calls, wall_ns, cycles, instructions, have_counts, mhz, e_pct }
}

fn format_ns(ns: u64) -> String {
    if ns >= 1_000_000 {
        let hundredths = (ns + 5_000) / 10_000;
        format!("{}.{:02} ms", hundredths / 100, hundredths % 100)
    } else if ns >= 1_000 {
        let tenths = (ns + 50) / 100;
        format!("{}.{} us", tenths / 10, tenths % 10)
    } else {
        format!("{ns} ns")
    }
}

fn report(regime: &str, label: &str, batches: &[clocks::Batch], bytes_per_call: u64, json: bool) {
    let s = summarize(batches);
    let ns = (s.wall_ns + s.calls / 2) / s.calls;
    let cyc = if s.have_counts { (s.cycles + s.calls / 2) / s.calls } else { 0 };
    let ins = if s.have_counts { (s.instructions + s.calls / 2) / s.calls } else { 0 };
    if json {
        println!(
            "{{\"regime\":\"{regime}\",\"label\":\"{label}\",\"calls\":{},\"wall_ns\":{ns},\"cycles\":{cyc},\"instructions\":{ins},\"mhz\":{},\"e_pct\":{}}}",
            s.calls, s.mhz, s.e_pct
        );
        return;
    }
    let cyc_str = if s.have_counts {
        let ipc = (s.instructions * 100 + s.cycles / 2).checked_div(s.cycles).unwrap_or(0);
        format!("{cyc:>11} cyc  {ins:>11} ins  {}.{:02} IPC  {:>4} MHz ({}% E)", ipc / 100, ipc % 100, s.mhz, s.e_pct)
    } else {
        "no cycle counts".to_owned()
    };
    let rate_str = if bytes_per_call > 0 {
        let mb_s = (bytes_per_call as u128 * s.calls as u128 * 1000 + (s.wall_ns as u128 / 2)) / s.wall_ns as u128;
        format!("  {mb_s:>5} MB/s")
    } else {
        String::new()
    };
    println!("{label:<32} {:>10}  (n={:<5})  {cyc_str}{rate_str}", format_ns(ns), s.calls);
}

fn run_oneshot(dir: &Path, op: &str) {
    initialize();
    let ctx = b"blincs-bench";
    let read_vk = |name: &str| -> VerifyingKey {
        let raw = fs::read(dir.join(name)).unwrap();
        VerifyingKey::try_from(raw.as_slice()).unwrap()
    };
    match op {
        "verify-64b" => {
            let vk = read_vk("vk_def.bin");
            let msg = fs::read(dir.join("msg_64.bin")).unwrap();
            let sig = fs::read(dir.join("sig_64.bin")).unwrap();
            black_box(vk.verify(ctx, &msg, &sig)).unwrap();
        }
        "verify-1m" => {
            let vk = read_vk("vk_def.bin");
            let msg = fs::read(dir.join("msg_1m.bin")).unwrap();
            let sig = fs::read(dir.join("sig_1m.bin")).unwrap();
            black_box(vk.verify(ctx, &msg, &sig)).unwrap();
        }
        "batch-verify-32" => {
            let vk = read_vk("vk_def.bin");
            let msg = fs::read(dir.join("msg_64.bin")).unwrap();
            let sig = fs::read(dir.join("sig_64.bin")).unwrap();
            let keys = [vk; 32];
            let spans = [SigSpan::new(0, sig.len()); 32];
            let mut out = [false; 32];
            assert_eq!(black_box(verify_batch(&keys, &spans, &sig, ctx, &msg, &mut out)), 32);
        }
        "sign-from-cache-64b" => {
            let cs: [u8; 36] = fs::read(dir.join("cs_def.bin")).unwrap().try_into().unwrap();
            let vk = read_vk("vk_def.bin");
            let cache = fs::read(dir.join("cache_def.bin")).unwrap();
            let msg = fs::read(dir.join("msg_64.bin")).unwrap();
            let sk = SigningKey::from_core_secret_and_cache(&cs, vk, &cache).unwrap();
            let rng = Randomness::initialize(&dir.join("blincs.salt")).unwrap();
            let mut ws = SigningWorkspace::new();
            black_box(sk.sign(&rng, &mut ws, ctx, &msg));
        }
        "compact-reload-sign-64b" => {
            let cs: [u8; 36] = fs::read(dir.join("cs_emb.bin")).unwrap().try_into().unwrap();
            let vk = read_vk("vk_emb.bin");
            let cache: [u8; blincs::COMPACT_CACHE_LEN] = fs::read(dir.join("cache_emb.bin")).unwrap().try_into().unwrap();
            let msg = fs::read(dir.join("msg_64.bin")).unwrap();
            let csk = CompactSigningKey::from_core_secret_and_cache(&cs, vk, &cache).unwrap();
            let mut sig = [0u8; EMBEDDED_SIG_LEN];
            csk.sign_into(&[0x5Au8; ENTROPY_LEN], ctx, &msg, &mut sig);
            black_box(sig);
        }
        _ => panic!("unknown --oneshot op: {op}"),
    }
}

fn run_cold_regime(exe: &Path, dir: &Path, json: bool) {
    if !json {
        println!("\n=== Regime 1: Cold Startup / One-Shot CLI (fresh OS process + initialize() + op) ===");
    }
    let trials = 15usize;
    for &(label, op) in &[
        ("cold-cli verify 64 B", "verify-64b"),
        ("cold-cli verify 1 MiB", "verify-1m"),
        ("cold-cli batch-verify 32x64B", "batch-verify-32"),
        ("cold-cli sign-cache 64 B", "sign-from-cache-64b"),
        ("cold-cli compact-sign 64 B", "compact-reload-sign-64b"),
    ] {
        // Untimed prime so the binary and fixture files are in OS page cache consistently.
        assert!(Command::new(exe).args(["--oneshot", dir.to_str().unwrap(), op]).status().unwrap().success());
        let mut samples = Vec::with_capacity(trials);
        for _ in 0..trials {
            let t0 = Instant::now();
            assert!(Command::new(exe).args(["--oneshot", dir.to_str().unwrap(), op]).status().unwrap().success());
            samples.push(t0.elapsed().as_nanos() as u64);
        }
        samples.sort_unstable();
        let med = samples[trials / 2];
        let p95 = samples[(trials * 95) / 100];
        let (min_ns, max_ns) = (samples[0], samples[trials - 1]);
        if json {
            println!(
                "{{\"regime\":\"cold\",\"label\":\"{label}\",\"trials\":{trials},\"median_ns\":{med},\"p95_ns\":{p95},\"min_ns\":{min_ns},\"max_ns\":{max_ns}}}"
            );
        } else {
            println!("{label:<32} {:>10}  (med, n={trials:<2}, p95={}, min={}, max={})", format_ns(med), format_ns(p95), format_ns(min_ns), format_ns(max_ns));
        }
    }
}

fn run_warm_idle_regime(
    sk: &SigningKey,
    vk: VerifyingKey,
    csk: &CompactSigningKey,
    rng: &Randomness,
    ws: &mut SigningWorkspace,
    ctx: &[u8],
    msg_64: &[u8],
    sig_64: &[u8],
    msg_1m: &[u8],
    sig_1m: &[u8],
    json: bool,
) {
    if !json {
        println!("\n=== Regime 2: Warm-Idle / Cold-Cache (clocks::measure_after_gaps_prepared: Busy 64 MiB + Idle 25 ms) ===");
    }
    let evict = vec![0x5Au8; 64 * 1024 * 1024];
    let mut dummy = 0u8;
    let keys32 = [vk; 32];
    let spans32 = [SigSpan::new(0, sig_64.len()); 32];
    let mut verdicts32 = [false; 32];
    let mut compact_out = [0u8; EMBEDDED_SIG_LEN];
    let trng = [0x5Au8; ENTROPY_LEN];

    for &(gap_name, gap, gap_ns, calls) in
        &[("busy64m", clocks::Gap::Busy(&evict), 10_000_000u64, 15u64), ("idle25ms", clocks::Gap::Idle, 25_000_000u64, 15u64)]
    {
        let b = clocks::measure_after_gaps_prepared(
            calls,
            gap,
            gap_ns,
            &mut dummy,
            |_| {},
            |_| {
                assert!(black_box(vk.verify(ctx, black_box(msg_64), black_box(sig_64))).is_ok());
            },
        );
        report("warm-idle", &format!("{gap_name} verify 64 B"), &[b.calls], 0, json);

        let b = clocks::measure_after_gaps_prepared(
            calls,
            gap,
            gap_ns,
            &mut dummy,
            |_| {},
            |_| {
                assert!(black_box(vk.verify(ctx, black_box(msg_1m), black_box(sig_1m))).is_ok());
            },
        );
        report("warm-idle", &format!("{gap_name} verify 1 MiB"), &[b.calls], msg_1m.len() as u64, json);

        let b = clocks::measure_after_gaps_prepared(
            calls,
            gap,
            gap_ns,
            &mut dummy,
            |_| {},
            |_| {
                assert_eq!(black_box(verify_batch(&keys32, &spans32, sig_64, ctx, msg_64, &mut verdicts32)), 32);
            },
        );
        report("warm-idle", &format!("{gap_name} batch-verify 32"), &[b.calls], 0, json);

        let b = clocks::measure_after_gaps_prepared(
            calls,
            gap,
            gap_ns,
            &mut dummy,
            |_| {},
            |_| {
                black_box(sk.sign(rng, ws, ctx, black_box(msg_64)));
            },
        );
        report("warm-idle", &format!("{gap_name} Default sign 64 B"), &[b.calls], 0, json);

        let b = clocks::measure_after_gaps_prepared(
            calls,
            gap,
            gap_ns,
            &mut dummy,
            |_| {},
            |_| {
                csk.sign_into(&trng, ctx, black_box(msg_64), &mut compact_out);
                black_box(&compact_out);
            },
        );
        report("warm-idle", &format!("{gap_name} Compact sign 64 B"), &[b.calls], 0, json);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("--oneshot") {
        run_oneshot(Path::new(&args[2]), &args[3]);
        return;
    }
    let mut regime = "all".to_owned();
    let mut json = false;
    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json = true,
            "--regime" => {
                i += 1;
                regime = args[i].clone();
            }
            other if other.starts_with("--regime=") => regime = other["--regime=".len()..].to_owned(),
            other => panic!("unknown arg: {other}"),
        }
        i += 1;
    }

    initialize();
    if !json {
        println!("wall clock: {}", clocks::WALL_CLOCK);
        println!("counter overhead: {}", clocks::read_overhead());
    }

    let workers = std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN);
    let dir: PathBuf = std::env::temp_dir().join(format!("blincs-bench-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let state = dir.join("blincs.salt");
    Randomness::create(&state).unwrap();
    let rng = Randomness::initialize(&state).unwrap();

    let cs_def = pack_core_secret(Shape::DEFAULT, &[0x42u8; ENTROPY_LEN]);
    let sk = SigningKey::from_core_secret(&cs_def, workers).unwrap();
    let vk = sk.verifying_key();
    let cache_def = sk.cache_bytes();

    let cs_emb = pack_core_secret(Shape::EMBEDDED, &[0x42u8; ENTROPY_LEN]);
    let emb_sk = SigningKey::from_core_secret(&cs_emb, workers).unwrap();
    let csk = CompactSigningKey::from_core_secret(&cs_emb).unwrap();
    let vk_emb = csk.verifying_key();
    let cache_emb = csk.cache_bytes();

    let mut ws = SigningWorkspace::new();
    let ctx = b"blincs-bench";
    let msg_64: Vec<u8> = (0..64usize).map(|j| (j.wrapping_mul(31) & 0xff) as u8).collect();
    let msg_1m: Vec<u8> = (0..1024 * 1024usize).map(|j| (j.wrapping_mul(31) & 0xff) as u8).collect();
    let sig_64 = sk.sign(&rng, &mut ws, ctx, &msg_64);
    let sig_1m = sk.sign(&rng, &mut ws, ctx, &msg_1m);

    if regime == "all" || regime == "cold" {
        fs::write(dir.join("cs_def.bin"), cs_def).unwrap();
        fs::write(dir.join("vk_def.bin"), vk.as_bytes()).unwrap();
        fs::write(dir.join("cache_def.bin"), &cache_def).unwrap();
        fs::write(dir.join("cs_emb.bin"), cs_emb).unwrap();
        fs::write(dir.join("vk_emb.bin"), vk_emb.as_bytes()).unwrap();
        fs::write(dir.join("cache_emb.bin"), cache_emb).unwrap();
        fs::write(dir.join("msg_64.bin"), &msg_64).unwrap();
        fs::write(dir.join("sig_64.bin"), sig_64.as_bytes()).unwrap();
        fs::write(dir.join("msg_1m.bin"), &msg_1m).unwrap();
        fs::write(dir.join("sig_1m.bin"), sig_1m.as_bytes()).unwrap();
        let exe = std::env::current_exe().unwrap();
        run_cold_regime(&exe, &dir, json);
    }

    if regime == "all" || regime == "warm-idle" {
        run_warm_idle_regime(&sk, vk, &csk, &rng, &mut ws, ctx, &msg_64, sig_64.as_bytes(), &msg_1m, sig_1m.as_bytes(), json);
    }

    if regime == "all" || regime == "hot" {
        if !json {
            println!("\n=== Regime 3: Hot Back-to-Back (clocks::measure steady-state) ===");
        }
        for _ in 0..4 {
            let s = sk.sign(&rng, &mut ws, ctx, b"warmup");
            vk.verify(ctx, b"warmup", s.as_bytes()).unwrap();
        }
        let b = clocks::measure(3, 100_000_000, || {
            black_box(SigningKey::from_core_secret(black_box(&cs_def), workers).unwrap());
        });
        report("hot", "Default [10,22] keygen", &b, 0, json);

        let b = clocks::measure(10, 100_000_000, || {
            black_box(SigningKey::from_core_secret_and_cache(black_box(&cs_def), vk, black_box(&cache_def)).unwrap());
        });
        report("hot", "Default [10,22] reload 256KiB", &b, 0, json);

        let b = clocks::measure(10, 100_000_000, || {
            black_box(SigningKey::from_core_secret(black_box(&cs_emb), workers).unwrap());
        });
        report("hot", "Embedded [9,13] keygen", &b, 0, json);

        let b = clocks::measure(10, 100_000_000, || {
            black_box(CompactSigningKey::from_core_secret_and_cache(black_box(&cs_emb), vk_emb, black_box(&cache_emb)).unwrap());
        });
        report("hot", "Compact [9,13] reload 2KiB", &b, 0, json);

        let b = clocks::measure(10, 100_000_000, || {
            black_box(emb_sk.sign(&rng, &mut ws, ctx, black_box(&[0xABu8; 32])));
        });
        report("hot", "Embedded [9,13] host sign 32 B", &b, 0, json);

        let mut compact_out = [0u8; EMBEDDED_SIG_LEN];
        let b = clocks::measure(10, 100_000_000, || {
            csk.sign_into(&[0x5Au8; ENTROPY_LEN], ctx, black_box(&[0xABu8; 32]), &mut compact_out);
            black_box(&compact_out);
        });
        report("hot", "Compact [9,13] MCU sign 32 B", &b, 0, json);

        for &(label, len) in &[("32 B", 32usize), ("64 B", 64), ("1 KiB", 1024), ("64 KiB", 65536), ("1 MiB", 1024 * 1024)] {
            let msg: Vec<u8> = (0..len).map(|j| (j.wrapping_mul(31) & 0xff) as u8).collect();
            let sig = sk.sign(&rng, &mut ws, ctx, &msg);
            vk.verify(ctx, &msg, sig.as_bytes()).unwrap();

            let sb = clocks::measure(10, 150_000_000, || {
                black_box(sk.sign(&rng, &mut ws, ctx, black_box(&msg)));
            });
            report("hot", &format!("sign slice {label}"), &sb, if len >= 65536 { len as u64 } else { 0 }, json);

            let vb = clocks::measure(12, 100_000_000, || {
                assert!(black_box(vk.verify(ctx, black_box(&msg), black_box(sig.as_bytes()))).is_ok());
            });
            report("hot", &format!("verify slice {label}"), &vb, if len >= 65536 { len as u64 } else { 0 }, json);

            if len == 64 || len == 1024 * 1024 {
                let vr = clocks::measure(10, 100_000_000, || {
                    let mut sink = vk.verifier(ctx, black_box(sig.as_bytes())).unwrap();
                    io::copy(&mut Cursor::new(black_box(&msg)), &mut sink).unwrap();
                    assert!(black_box(sink.verify()).is_ok());
                });
                report("hot", &format!("verify stream {label}"), &vr, if len >= 65536 { len as u64 } else { 0 }, json);
            }
        }

        let digest = [0xABu8; 32];
        let sig_d = sk.sign(&rng, &mut ws, ctx, &digest);
        let keys32 = [vk; 32];
        let spans32 = [SigSpan::new(0, sig_d.len()); 32];
        let mut verdicts32 = [false; 32];
        let bb = clocks::measure(10, 100_000_000, || {
            assert_eq!(black_box(verify_batch(&keys32, &spans32, sig_d.as_bytes(), ctx, &digest, &mut verdicts32)), 32);
        });
        report("hot", "batch verify 32 sigs", &bb, 0, json);
    }

    let _ = fs::remove_dir_all(&dir);
}
