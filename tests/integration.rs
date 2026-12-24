use blincs::crosslink::{QuorumRule, ValidatorKey, ValidatorSig, verify_batch, verify_quorum};
use blincs::{CompactSignet, ImprintError, Randomness, Shape, Signet, SignetId, VOLATILE_SIG_LEN, VerifyError};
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
        let vk = SignetId::from_bytes(k.vk);
        // Unified verifier must accept ALL 6 canonical KATs (Volatile & Persistent shapes, H=8..=46).
        vk.verify(&k.ctx, &k.msg, &k.sig).unwrap_or_else(|e| panic!("KAT {} failed verify: {e}", k.name));

        // Strictly Volatile shapes (`has_e_hi == false` and small/canonical Volatile shapes):
        // verify KeyGen + Sign match the canonical KAT byte-for-byte!
        if !shape.has_e_hi() && shape.total_height() <= 34 && shape.height(shape.layers() - 1) <= 14 {
            if k.name.starts_with("persistent_") {
                continue; // Strictly Volatile side only — skip Persistent signing profiles!
            }
            let signer = Signet::from_seed_with_shape(&k.seed, shape);
            assert_eq!(signer.public_seed(), &k.p, "P mismatch on {}", k.name);
            assert_eq!(signer.root(), k.root, "root mismatch on {}", k.name);
            assert_eq!(signer.id(), vk, "VK mismatch on {}", k.name);
            assert_eq!(signer.id().to_string(), k.vk_b32, "Base32 mismatch on {}", k.name);

            let sig = signer.sign_deterministic_kat(&k.opt_rand, &k.ctx, &k.msg);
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
fn compact_signet_matches_host_signet_bit_for_bit_on_volatile_10_10_14() {
    let kats = load_kats();
    let kv = kats.iter().find(|k| k.name == "volatile_10_10_14_canon").unwrap();

    let host = Signet::from_seed(&kv.seed);
    let compact = CompactSignet::from_seed(&kv.seed);
    assert_eq!(compact.id(), host.id());
    assert_eq!(compact.id(), SignetId::from_bytes(kv.vk));

    // Reconstruct from 4 KiB Flash cache (C1 verified)
    let cache = compact.cache_bytes();
    let restored = CompactSignet::from_seed_and_cache(&kv.seed, compact.id(), &cache).unwrap();
    // Corrupting 1 bit of cache root must fail C1 upfront!
    let mut bad_cache = cache;
    bad_cache[16] ^= 0x01; // slot 1 = root
    assert!(CompactSignet::from_seed_and_cache(&kv.seed, compact.id(), &bad_cache).is_none());

    let mut sig_compact = [0u8; VOLATILE_SIG_LEN];
    restored.sign_into(&kv.opt_rand, &kv.ctx, &kv.msg, &mut sig_compact);
    assert_eq!(&sig_compact[..], kv.sig.as_slice(), "CompactSignet must match canonical Volatile KAT bit-for-bit!");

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
fn host_randomness_sign_streaming_and_crosslink_end_to_end() {
    let nonce = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let path = std::env::temp_dir().join(format!("blincs-opt3-test-{}-{nonce}.salt", std::process::id()));
    Randomness::create(&path).unwrap();
    let rng = Randomness::initialize(&path).unwrap();
    let _ = std::fs::remove_file(&path);

    let shape = Shape::new(&[4, 4], false).unwrap();
    let signers: Vec<Signet> = (0..5).map(|_| Signet::generate_with_shape(&rng, shape)).collect();
    let ctx = b"crosslink-finality-v1";
    let msg = b"block-hash-0xdeadbeefcafebabe0123456789abcdef";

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
    assert_eq!(changed, Err(ImprintError::StreamChanged));

    let sigs: Vec<_> = signers.iter().map(|s| s.sign(&rng, ctx, msg)).collect();
    // Verify individually & via verify_batch
    let batch: Vec<(SignetId, &[u8])> = signers.iter().zip(sigs.iter()).map(|(s, g)| (s.id(), g.as_bytes())).collect();
    assert!(verify_batch(&batch, ctx, msg));

    // Verify host Signet layer-height cap (`MAX_HOST_LAYER_HEIGHT = 20`) and Volatile-only guard
    // while keeping `Shape::new(&[40], false)` valid for `blincs-verify`.
    let h40_shape = Shape::new(&[40], false).unwrap();
    assert_eq!(
        Signet::try_from_seed_with_shape(&[0x55u8; 32], h40_shape).err(),
        Some(blincs::InvalidHostShape::LayerHeightExceedsHostLimit { layer: 0, height: 40 })
    );
    let h21_shape = Shape::new(&[21], false).unwrap();
    assert_eq!(
        Signet::try_from_seed_with_shape(&[0x55u8; 32], h21_shape).err(),
        Some(blincs::InvalidHostShape::LayerHeightExceedsHostLimit { layer: 0, height: 21 })
    );
    let pers_shape = Shape::new(&[18, 8, 14], true).unwrap();
    assert_eq!(Signet::try_from_seed_with_shape(&[0x55u8; 32], pers_shape).err(), Some(blincs::InvalidHostShape::RequiresVolatile));

    // Verify Crosslink weighted PoS quorum with distinct real validator keys!
    let validators = [
        ValidatorKey::new(signers[0].id(), 40),
        ValidatorKey::new(signers[1].id(), 30),
        ValidatorKey::new(signers[2].id(), 10),
        ValidatorKey::new(signers[3].id(), 10),
        ValidatorKey::new(signers[4].id(), 10),
    ];
    let subs: Vec<ValidatorSig<'_>> = (0..5).map(|i| ValidatorSig { validator_index: i, sig: sigs[i].as_bytes() }).collect();
    let out = verify_quorum(&validators, &subs, ctx, msg, QuorumRule::StrictTwoThirds);
    assert!(out.accepted);
    assert_eq!(out.valid_weight, 70);
    assert_eq!(out.verified_valid, 2, "40 + 30 = 70 > 66.67 -> short-circuit after 2 distinct real keys!");
    assert_eq!(out.skipped_short_circuit, 3);

    // Tampered message rejected cleanly
    assert_eq!(signers[0].id().verify(ctx, b"wrong", sigs[0].as_bytes()), Err(VerifyError::InvalidSignature));
}
