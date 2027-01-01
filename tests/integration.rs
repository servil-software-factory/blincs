use blincs::{
    CORE_SECRET_LEN, CompactSigningKey, DEFAULT_SIG_LEN, EMBEDDED_SIG_LEN, InvalidCache, InvalidCoreSecret, MalformedSignature, Randomness, Shape, SigSpan,
    SignError, Signature, SigningKey, SigningWorkspace, VerifyError, VerifyingKey, cache_len, initialize, pack_core_secret, verify_batch,
};
use core::num::NonZeroUsize;
use std::time::{SystemTime, UNIX_EPOCH};

fn from_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn test_workers() -> NonZeroUsize {
    std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN)
}

fn test_rng(tag: &str) -> Randomness {
    let nonce = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let path = std::env::temp_dir().join(format!("blincs-opt3-{tag}-{}-{nonce}.salt", std::process::id()));
    Randomness::create(&path).unwrap();
    let rng = Randomness::initialize(&path).unwrap();
    let _ = std::fs::remove_file(&path);
    rng
}

struct Kat {
    name: String,
    shape4: [u8; 4],
    core_secret: [u8; CORE_SECRET_LEN],
    opt_rand: [u8; 32],
    ctx: Vec<u8>,
    msg: Vec<u8>,
    vk: [u8; 24],
    root: [u8; 16],
    p: [u8; 32],
    sig: Vec<u8>,
}

fn load_kats() -> Vec<Kat> {
    let raw = include_str!("../test_vectors/blincs_opt3_designx_kat.json");
    let mut out = Vec::new();
    for line in raw.lines() {
        let t = line.trim();
        if !t.starts_with('{') {
            continue;
        }
        let field = |k: &str| -> String {
            let pat = format!("\"{k}\":\"");
            let start = t.find(&pat).unwrap() + pat.len();
            let end = t[start..].find('"').unwrap() + start;
            t[start..end].to_string()
        };
        out.push(Kat {
            name: field("name"),
            shape4: from_hex(&field("shape4")).try_into().unwrap(),
            core_secret: from_hex(&field("core_secret")).try_into().unwrap(),
            opt_rand: from_hex(&field("opt_rand")).try_into().unwrap(),
            ctx: from_hex(&field("ctx")),
            msg: from_hex(&field("msg")),
            vk: from_hex(&field("vk")).try_into().unwrap(),
            root: from_hex(&field("root")).try_into().unwrap(),
            p: from_hex(&field("p")).try_into().unwrap(),
            sig: from_hex(&field("sig")),
        });
    }
    assert_eq!(out.len(), 6);
    out
}

#[test]
fn all_profiles_keygen_cache_verify_and_randomized_sign_match_canonical_kats() {
    initialize();
    let workers = test_workers();
    let rng = test_rng("kats");
    let mut ws = SigningWorkspace::new();
    let kats = load_kats();

    for k in &kats {
        let shape = Shape::from_bytes(k.shape4).unwrap();
        let vk = VerifyingKey::from_bytes(k.vk);
        assert_eq!(vk.as_ref(), &k.vk);
        assert_eq!(VerifyingKey::try_from(k.vk.as_slice()), Ok(vk));

        // 1. Unified verifier accepts all 6 canonical KATs byte-for-byte.
        vk.verify(&k.ctx, &k.msg, &k.sig).unwrap_or_else(|e| panic!("KAT {} failed verify: {e}", k.name));

        // 2. KeyGen from core_secret reproduces P, root, and VK bit-for-bit across all 6 profiles.
        let sk = SigningKey::from_core_secret(&k.core_secret, workers).unwrap();
        assert_eq!(sk.core_secret(), &k.core_secret);
        assert_eq!(sk.shape(), shape);
        assert_eq!(sk.public_seed(), &k.p, "P mismatch on {}", k.name);
        assert_eq!(sk.root(), k.root, "root mismatch on {}", k.name);
        assert_eq!(sk.verifying_key(), vk, "VK mismatch on {}", k.name);

        // 3. Frontier cache export + instant verified reload + corruption rejection.
        let cache = sk.cache_bytes();
        assert_eq!(cache.len(), cache_len(shape));
        let restored = SigningKey::from_core_secret_and_cache(&k.core_secret, vk, &cache).unwrap();
        assert_eq!(restored.verifying_key(), vk);
        let mut bad_cache = cache.clone();
        bad_cache[0] ^= 0x80;
        assert_eq!(SigningKey::from_core_secret_and_cache(&k.core_secret, vk, &bad_cache).err(), Some(InvalidCache));
        assert_eq!(SigningKey::from_core_secret_and_cache(&k.core_secret, vk, &cache[..cache.len() - 1]).err(), Some(InvalidCache));

        // 4. Randomized host signing produces valid signatures with distinct per-signature salts R.
        let sig1 = restored.sign(&rng, &mut ws, &k.ctx, &k.msg);
        let sig2 = restored.sign(&rng, &mut ws, &k.ctx, &k.msg);
        assert_eq!(sig1.len(), shape.sig_len());
        if shape == Shape::DEFAULT {
            assert_eq!(sig1.len(), DEFAULT_SIG_LEN);
        } else if shape == Shape::EMBEDDED {
            assert_eq!(sig1.len(), EMBEDDED_SIG_LEN);
        }
        assert_eq!(sig1.as_ref(), sig1.as_bytes());
        assert_eq!(Signature::from_bytes(sig1.as_bytes()).unwrap(), sig1);
        assert_ne!(&sig1.as_bytes()[36..68], &sig2.as_bytes()[36..68], "randomized host signatures must have distinct salts R");
        vk.verify(&k.ctx, &k.msg, sig1.as_bytes()).unwrap();
        vk.verify(&k.ctx, &k.msg, sig2.as_bytes()).unwrap();
    }
}

#[test]
fn wots_mt_cns_unranking_matches_normative_spec_kat() {
    let d: [u8; 16] = [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff];
    let want: [u8; 64] = [
        1, 0, 0, 0, 1, 0, 2, 0, 3, 3, 1, 3, 3, 1, 1, 2, 1, 4, 4, 0, 3, 0, 2, 1, 0, 0, 1, 3, 2, 4, 1, 2, 0, 0, 0, 2, 1, 0, 2, 4, 1, 2, 0, 0, 4, 0, 0, 0, 4, 3,
        2, 1, 0, 3, 0, 0, 1, 2, 0, 3, 2, 2, 1, 0,
    ];
    assert_eq!(blincs_verify::__internal::wots_mt_unrank(&d), want);
}

#[test]
fn compact_and_host_signing_keys_share_identical_2kib_cache_and_match_kat_bit_for_bit() {
    initialize();
    let kats = load_kats();
    let kv = kats.iter().find(|k| k.name == "embedded_9_13_canon").unwrap();

    let host = SigningKey::from_core_secret(&kv.core_secret, test_workers()).unwrap();
    let compact = CompactSigningKey::from_core_secret(&kv.core_secret).unwrap();
    assert_eq!(compact.verifying_key(), host.verifying_key());
    assert_eq!(compact.verifying_key(), VerifyingKey::from_bytes(kv.vk));
    assert_eq!(compact.shape(), Shape::EMBEDDED);
    assert_eq!(compact.shape(), host.shape());
    assert_eq!(compact.core_secret(), &kv.core_secret);
    assert_eq!(compact.public_seed(), host.public_seed());
    assert_eq!(compact.root(), host.root());

    // Unified 2 KiB cache format is byte-for-byte interchangeable between host and MCU!
    let host_cache = host.cache_bytes();
    let compact_cache = compact.cache_bytes();
    assert_eq!(host_cache.len(), 2_048);
    assert_eq!(host_cache.as_ref(), compact_cache.as_slice());
    let host_from_compact = SigningKey::from_core_secret_and_cache(&kv.core_secret, compact.verifying_key(), &compact_cache).unwrap();
    assert_eq!(host_from_compact.verifying_key(), host.verifying_key());
    let compact_from_host =
        CompactSigningKey::from_core_secret_and_cache(&kv.core_secret, host.verifying_key(), host_cache.as_ref().try_into().unwrap()).unwrap();
    assert_eq!(compact_from_host.verifying_key(), compact.verifying_key());

    // CompactSigningKey rejects non-Embedded core secrets cleanly.
    let def_cs = pack_core_secret(Shape::DEFAULT, &[0x42u8; 32]);
    assert_eq!(CompactSigningKey::from_core_secret(&def_cs).err(), Some(InvalidCoreSecret::UnsupportedShape(Shape::DEFAULT)));
    let bad_cs = [0u8; CORE_SECRET_LEN];
    assert!(matches!(CompactSigningKey::from_core_secret(&bad_cs), Err(InvalidCoreSecret::InvalidShape(_))));

    // Corrupting any frontier root (slots 0..128) fails C1 root commitment upfront.
    for slot in [0usize, 1, 63, 64, 127] {
        let mut bad_node = compact_cache;
        bad_node[slot * 16] ^= 0x80;
        assert_eq!(
            CompactSigningKey::from_core_secret_and_cache(&kv.core_secret, compact.verifying_key(), &bad_node).err(),
            Some(InvalidCache),
            "corrupted frontier slot {slot} must be rejected at load time"
        );
    }

    let mut sig_compact = [0u8; EMBEDDED_SIG_LEN];
    compact_from_host.sign_into(&kv.opt_rand, &kv.ctx, &kv.msg, &mut sig_compact);
    assert_eq!(&sig_compact[..], kv.sig.as_slice(), "CompactSigningKey must match Official Embedded [9, 13] KAT bit-for-bit!");

    // Streaming sign_with_into matches bit-for-bit.
    let mut sig_stream = [0u8; EMBEDDED_SIG_LEN];
    compact_from_host
        .sign_with_into(
            &kv.opt_rand,
            &kv.ctx,
            |push| {
                for ch in kv.msg.chunks(7) {
                    push(ch);
                }
                Ok::<(), ()>(())
            },
            &mut sig_stream,
        )
        .unwrap();
    assert_eq!(sig_stream, sig_compact);
}

#[test]
fn host_randomness_sign_streaming_and_batch_verify_end_to_end() {
    initialize();
    let workers = test_workers();
    let rng = test_rng("e2e");
    let mut ws = SigningWorkspace::new();

    let shape = Shape::new(&[4, 4]).unwrap();
    let signers: Vec<SigningKey> = (0..5).map(|_| SigningKey::generate(&rng, shape, workers)).collect();
    let emb_sk = SigningKey::generate(&rng, Shape::EMBEDDED, workers);
    assert_eq!(emb_sk.shape(), Shape::EMBEDDED);
    let ctx = b"multi-party-approval-v1";
    let msg = b"digest-0xdeadbeefcafebabe0123456789abcdef";

    // Signature::from_bytes rejects malformed wire bytes cleanly.
    assert_eq!(Signature::from_bytes(&[0u8; 16]), Err(MalformedSignature));

    // Streaming sign detects stream mutation between passes.
    let mut pass = 0usize;
    let changed = signers[0].sign_with(&rng, &mut ws, ctx, |push| {
        pass += 1;
        if pass == 1 {
            push(b"first")
        } else {
            push(b"second")
        }
        Ok::<(), ()>(())
    });
    assert_eq!(changed, Err(SignError::StreamChanged));

    // Streaming sign succeeds and verifies cleanly when stream is stable.
    let stream_sig = signers[0]
        .sign_with(&rng, &mut ws, ctx, |push| {
            for ch in msg.chunks(11) {
                push(ch);
            }
            Ok::<(), ()>(())
        })
        .unwrap();
    signers[0].verifying_key().verify(ctx, msg, stream_sig.as_bytes()).unwrap();

    // Unified bounded cache sizing across profiles (Default [10, 22], Embedded [9, 13], Expert [40]).
    assert_eq!(cache_len(Shape::DEFAULT), 262_144);
    assert_eq!(cache_len(Shape::EMBEDDED), 2_048);
    assert_eq!(cache_len(Shape::new(&[40]).unwrap()), 262_144);

    // Flat verify_batch reports exact per-signature boolean verdicts (ready for quorum callers).
    let sigs: Vec<_> = signers.iter().map(|s| s.sign(&rng, &mut ws, ctx, msg)).collect();
    let keys: Vec<VerifyingKey> = signers.iter().map(SigningKey::verifying_key).collect();
    let mut blob = Vec::new();
    let mut spans = Vec::new();
    for s in &sigs {
        let off = blob.len();
        blob.extend_from_slice(s.as_bytes());
        spans.push(SigSpan::new(off, s.len()));
    }
    let mut verdicts = [false; 5];
    assert_eq!(verify_batch(&keys, &spans, &blob, ctx, msg, &mut verdicts), 5);
    assert_eq!(verdicts, [true; 5]);

    // Tamper signature #2 in blob -> exactly verdict #2 flips to false.
    blob[spans[2].offset + 100] ^= 0x01;
    assert_eq!(verify_batch(&keys, &spans, &blob, ctx, msg, &mut verdicts), 4);
    assert_eq!(verdicts, [true, true, false, true, true]);

    // Tampered message rejected cleanly.
    assert_eq!(signers[0].verifying_key().verify(ctx, b"wrong", sigs[0].as_bytes()), Err(VerifyError::InvalidSignature));
}
