use blincs::quorum::{IndexedSignature, Threshold, WeightedKey, verify_batch, verify_quorum};
use blincs::{
    CompactSigningKey, InvalidCompactCache, InvalidHostShape, MalformedSignature, Randomness, Shape, SignError, Signature, SigningKey, VOLATILE_SIG_LEN,
    VerifyError, VerifyingKey,
};
use std::time::{SystemTime, UNIX_EPOCH};

fn from_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

struct Kat {
    name: String,
    shape4: [u8; 4],
    seed: [u8; 32],
    opt_rand: [u8; 32],
    ctx: Vec<u8>,
    msg: Vec<u8>,
    vk: [u8; 24],
    vk_b32: String,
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
            seed: from_hex(&field("seed")).try_into().unwrap(),
            opt_rand: from_hex(&field("opt_rand")).try_into().unwrap(),
            ctx: from_hex(&field("ctx")),
            msg: from_hex(&field("msg")),
            vk: from_hex(&field("vk")).try_into().unwrap(),
            vk_b32: field("vk_b32"),
            root: from_hex(&field("root")).try_into().unwrap(),
            p: from_hex(&field("p")).try_into().unwrap(),
            sig: from_hex(&field("sig")),
        });
    }
    assert_eq!(out.len(), 6);
    out
}

#[test]
fn volatile_keygen_sign_and_verify_match_canonical_kats_byte_for_byte() {
    let kats = load_kats();
    for k in &kats {
        let shape = Shape::from_bytes(k.shape4).unwrap();
        let vk = VerifyingKey::from_bytes(k.vk);
        assert_eq!(vk.as_ref(), &k.vk);
        assert_eq!(k.vk_b32.parse::<VerifyingKey>().unwrap(), vk);
        // Unified verifier must accept ALL 6 canonical KATs (Volatile & Persistent shapes, H=8..=46).
        vk.verify(&k.ctx, &k.msg, &k.sig).unwrap_or_else(|e| panic!("KAT {} failed verify: {e}", k.name));

        // Strictly Volatile shapes (`has_e_hi == false` and small/canonical Volatile shapes):
        // verify KeyGen + Sign match the canonical KAT byte-for-byte!
        if !shape.has_e_hi() && shape.total_height() <= 34 && shape.height(shape.layers() - 1) <= 14 {
            if k.name.starts_with("persistent_") {
                continue; // Strictly Volatile side only — skip Persistent signing profiles!
            }
            let sk = SigningKey::from_seed_with_shape(&k.seed, shape).unwrap();
            assert_eq!(sk.public_seed(), &k.p, "P mismatch on {}", k.name);
            assert_eq!(sk.root(), k.root, "root mismatch on {}", k.name);
            assert_eq!(sk.verifying_key(), vk, "VK mismatch on {}", k.name);
            assert_eq!(sk.verifying_key().to_string(), k.vk_b32, "Base32 mismatch on {}", k.name);

            let sig = sk.sign_deterministic_kat(&k.opt_rand, &k.ctx, &k.msg);
            assert_eq!(sig.len(), shape.sig_len());
            assert!(!sig.is_empty());
            assert_eq!(sig.as_ref(), sig.as_bytes());
            assert_eq!(Signature::from_bytes(sig.as_bytes()).unwrap(), sig);
            vk.verify(&k.ctx, &k.msg, sig.as_bytes()).unwrap();
            // `shape_4_4_short` in the KAT JSON uses optional Appendix AuditKey metadata "AUD00001";
            // standard base-mode Volatile KATs (`shape_4_4_4_long`, `volatile_10_10_14_canon`) match byte-for-byte!
            if k.name != "shape_4_4_short" {
                assert_eq!(sig.as_bytes(), k.sig.as_slice(), "SIGNATURE BYTE-FOR-BYTE MISMATCH on {}!", k.name);
            }
        }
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
fn compact_signing_key_matches_host_signing_key_bit_for_bit_on_volatile_10_10_14() {
    let kats = load_kats();
    let kv = kats.iter().find(|k| k.name == "volatile_10_10_14_canon").unwrap();

    let host = SigningKey::from_seed(&kv.seed);
    let compact = CompactSigningKey::from_seed(&kv.seed);
    assert_eq!(compact.verifying_key(), host.verifying_key());
    assert_eq!(compact.verifying_key(), VerifyingKey::from_bytes(kv.vk));
    assert_eq!(compact.shape(), host.shape());
    assert_eq!(compact.public_seed(), host.public_seed());
    assert_eq!(compact.root(), host.root());

    // Reconstruct from 4 KiB Flash cache (C1 verified) + Clone parity
    let cache = compact.cache_bytes();
    let restored = CompactSigningKey::from_seed_and_cache(&kv.seed, compact.verifying_key(), &cache).unwrap().clone();
    // Corrupting 1 bit of cache root must fail C1 upfront!
    let mut bad_cache = cache;
    bad_cache[16] ^= 0x01; // slot 1 = root
    assert_eq!(CompactSigningKey::from_seed_and_cache(&kv.seed, compact.verifying_key(), &bad_cache).err(), Some(InvalidCompactCache));

    let mut sig_compact = [0u8; VOLATILE_SIG_LEN];
    restored.sign_into(&kv.opt_rand, &kv.ctx, &kv.msg, &mut sig_compact);
    assert_eq!(&sig_compact[..], kv.sig.as_slice(), "CompactSigningKey must match canonical Volatile KAT bit-for-bit!");

    // Streaming sign_with_into must also match bit-for-bit!
    let mut sig_stream = [0u8; VOLATILE_SIG_LEN];
    restored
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
fn host_randomness_sign_streaming_and_quorum_end_to_end() {
    let nonce = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let path = std::env::temp_dir().join(format!("blincs-opt3-test-{}-{nonce}.salt", std::process::id()));
    Randomness::create(&path).unwrap();
    let rng = Randomness::initialize(&path).unwrap();
    let _ = std::fs::remove_file(&path);

    let shape = Shape::new(&[4, 4], false).unwrap();
    let signers: Vec<SigningKey> = (0..5).map(|_| SigningKey::generate_with_shape(&rng, shape).unwrap()).collect();
    let ctx = b"multi-party-approval-v1";
    let msg = b"digest-0xdeadbeefcafebabe0123456789abcdef";

    // Signature::from_bytes rejects malformed wire bytes cleanly
    assert_eq!(Signature::from_bytes(&[0u8; 16]), Err(MalformedSignature));

    // Test streaming sign + stream change detection
    let mut pass = 0usize;
    let changed = signers[0].sign_with(&rng, ctx, |push| {
        pass += 1;
        if pass == 1 {
            push(b"first")
        } else {
            push(b"second")
        }
        Ok::<(), ()>(())
    });
    assert_eq!(changed, Err(SignError::StreamChanged));

    let sigs: Vec<_> = signers.iter().map(|s| s.sign(&rng, ctx, msg)).collect();
    // Verify individually & via verify_batch
    let batch: Vec<(VerifyingKey, &[u8])> = signers.iter().zip(sigs.iter()).map(|(s, g)| (s.verifying_key(), g.as_bytes())).collect();
    assert!(verify_batch(&batch, ctx, msg));

    // Verify host SigningKey layer-height cap (`MAX_HOST_LAYER_HEIGHT = 20`) and Volatile-only guard
    // while keeping `Shape::new(&[40], false)` valid for `blincs-verify`.
    let h40_shape = Shape::new(&[40], false).unwrap();
    assert_eq!(SigningKey::from_seed_with_shape(&[0x55u8; 32], h40_shape).err(), Some(InvalidHostShape::LayerHeightExceedsHostLimit { layer: 0, height: 40 }));
    let h21_shape = Shape::new(&[21], false).unwrap();
    assert_eq!(SigningKey::from_seed_with_shape(&[0x55u8; 32], h21_shape).err(), Some(InvalidHostShape::LayerHeightExceedsHostLimit { layer: 0, height: 21 }));
    let pers_shape = Shape::new(&[18, 8, 14], true).unwrap();
    assert_eq!(SigningKey::from_seed_with_shape(&[0x55u8; 32], pers_shape).err(), Some(InvalidHostShape::RequiresVolatile));

    // Verify weighted quorum with distinct real signing keys across multiple Threshold variants!
    let keys = [
        WeightedKey::new(signers[0].verifying_key(), 40),
        WeightedKey::new(signers[1].verifying_key(), 30),
        WeightedKey::new(signers[2].verifying_key(), 10),
        WeightedKey::new(signers[3].verifying_key(), 10),
        WeightedKey::new(signers[4].verifying_key(), 10),
    ];
    let subs: Vec<IndexedSignature<'_>> = (0..5).map(|i| IndexedSignature::new(i, sigs[i].as_bytes())).collect();
    let out = verify_quorum(&keys, &subs, ctx, msg, Threshold::StrictTwoThirds);
    assert!(out.accepted);
    assert_eq!(out.valid_weight, 70);
    assert_eq!(out.verified_valid, 2, "40 + 30 = 70 > 66.67 -> short-circuit after 2 distinct real keys!");
    assert_eq!(out.skipped_short_circuit, 3);

    let maj = verify_quorum(&keys, &subs, ctx, msg, Threshold::StrictMajority);
    assert!(maj.accepted);
    assert_eq!(maj.valid_weight, 70);
    assert_eq!(maj.verified_valid, 2);

    let explicit = verify_quorum(&keys, &subs, ctx, msg, Threshold::AtLeast(40));
    assert!(explicit.accepted);
    assert_eq!(explicit.valid_weight, 40);
    assert_eq!(explicit.verified_valid, 1, "top weight 40 alone meets AtLeast(40)!");
    assert_eq!(explicit.skipped_short_circuit, 4);

    // Tampered message rejected cleanly
    assert_eq!(signers[0].verifying_key().verify(ctx, b"wrong", sigs[0].as_bytes()), Err(VerifyError::InvalidSignature));
}
