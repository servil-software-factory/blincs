#[cfg(feature = "std")]
use blincs_verify::crosslink::verify_quorum;
use blincs_verify::crosslink::{QuorumRule, ValidatorKey, ValidatorSig, verify_batch, verify_quorum_no_alloc};
use blincs_verify::{InvalidShape, Shape, SignetId, VerifyError};

fn from_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

struct Kat {
    name: String,
    shape4: [u8; 4],
    ctx: Vec<u8>,
    msg: Vec<u8>,
    vk: [u8; 24],
    vk_b32: String,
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
        let s4 = from_hex(&field("shape4"));
        let vk = from_hex(&field("vk"));
        out.push(Kat {
            name: field("name"),
            shape4: s4.try_into().unwrap(),
            ctx: from_hex(&field("ctx")),
            msg: from_hex(&field("msg")),
            vk: vk.try_into().unwrap(),
            vk_b32: field("vk_b32"),
            sig: from_hex(&field("sig")),
        });
    }
    assert_eq!(out.len(), 6, "expected all 6 Option 3 + Design X KATs");
    out
}

#[test]
fn verify_all_six_canonical_option3_designx_kats_slice_and_stream() {
    let kats = load_kats();
    for k in &kats {
        let shape = Shape::from_bytes(k.shape4).expect("valid KAT shape4");
        assert_eq!(k.sig.len(), shape.sig_len(), "sig_len mismatch for {}", k.name);
        let id = SignetId::from_bytes(k.vk);
        assert_eq!(id.to_string(), k.vk_b32, "Base32 mismatch for {}", k.name);
        assert_eq!(SignetId::from_base32(&k.vk_b32).unwrap(), id);

        // 1. Slice verification
        id.verify(&k.ctx, &k.msg, &k.sig).unwrap_or_else(|e| panic!("KAT {} failed slice verify: {e}", k.name));

        // 2. Streaming verification across multiple chunk sizes (1 B, 7 B, 64 B)
        for chunk_sz in [1usize, 7, 64] {
            let mut sink = id.verifier(&k.ctx, &k.sig).unwrap();
            for chunk in k.msg.chunks(chunk_sz) {
                sink.update(chunk);
            }
            sink.verify().unwrap_or_else(|e| panic!("KAT {} failed streaming (chunk={chunk_sz}): {e}", k.name));
        }

        // 3. Bit-flip negative controls across header, FORS, WOTS, HT, VK, ctx, msg
        for off in [0usize, 4, 40, shape.header_len(), shape.header_len() + 200, k.sig.len() - 1] {
            let mut bad = k.sig.clone();
            bad[off] ^= 0x01;
            assert!(id.verify(&k.ctx, &k.msg, &bad).is_err(), "bit flip at {off} must fail ({})", k.name);
        }
        let mut bad_vk = k.vk;
        bad_vk[23] ^= 0x80;
        assert_eq!(SignetId::from_bytes(bad_vk).verify(&k.ctx, &k.msg, &k.sig), Err(VerifyError::InvalidSignature));
        let mut bad_msg = k.msg.clone();
        bad_msg[0] ^= 0x01;
        assert_eq!(id.verify(&k.ctx, &bad_msg, &k.sig), Err(VerifyError::InvalidSignature));
        let mut bad_ctx = k.ctx.clone();
        bad_ctx.push(0x00);
        assert_eq!(id.verify(&bad_ctx, &k.msg, &k.sig), Err(VerifyError::InvalidSignature));
    }
}

#[test]
fn shape4_and_header_upfront_negative_controls() {
    // Reject bad version, bad layer heights, H < 8, H > 46, trailing nonzero, invalid has_e_hi.
    assert_eq!(Shape::from_bytes(0x0000_0000u32.to_le_bytes()), Err(InvalidShape::UnsupportedVersion(0)));
    assert_eq!(Shape::from_bytes(0x1000_0000u32.to_le_bytes()), Err(InvalidShape::UnsupportedVersion(2)));
    assert_eq!(Shape::new(&[4, 3], false), Err(InvalidShape::InvalidTotalHeight(7)));
    assert_eq!(Shape::new(&[20, 20, 7], false), Err(InvalidShape::InvalidTotalHeight(47)));
    assert_eq!(Shape::new(&[41], false), Err(InvalidShape::InvalidLayerHeight));
    // Redundant has_e_hi=1 on [18, 13] (H = 31 <= 18 + 13 = 31): 0x0c000d49
    assert_eq!(Shape::from_bytes(0x0c00_0d49u32.to_le_bytes()), Err(InvalidShape::InvalidEHiGeometry));
    // h_0 = 10 < 18 with has_e_hi=1 on [10, 10, 14]: 0x0c038a2a
    assert_eq!(Shape::from_bytes(0x0c03_8a2au32.to_le_bytes()), Err(InvalidShape::InvalidEHiGeometry));
    // Non-canonical Base32 trailing bits rejected
    assert!(SignetId::from_base32("uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6pprb").is_err());
    // Uppercase Base32 rejected
    assert!(SignetId::from_base32("UOHV3OFCQFX4IV6YYTDDNOPK3XNSGI5B7V6PPRA").is_err());
    // Context > 255 rejected upfront
    let kats = load_kats();
    let k = &kats[5]; // volatile_10_10_14_canon
    let id = SignetId::from_bytes(k.vk);
    assert_eq!(id.verify(&[0u8; 256], &k.msg, &k.sig), Err(VerifyError::ContextTooLong));
    // Non-canonical e_hi >= 2^{H - h_0 - 13} on persistent_18_8_14_h40 (rem_hi = 9 -> limit = 512)
    let k40 = &kats[3];
    let mut bad_ehi = k40.sig.clone();
    bad_ehi[4..8].copy_from_slice(&512u32.to_le_bytes());
    assert_eq!(SignetId::from_bytes(k40.vk).verify(&k40.ctx, &k40.msg, &bad_ehi), Err(VerifyError::InvalidHeader));
}

#[test]
fn crosslink_quorum_rules_exact_u128_and_dual_short_circuit() {
    // 1. Exact 2/3 boundary tests & u64::MAX overflow immunity
    assert!(!QuorumRule::StrictTwoThirds.meets(0, 0));
    assert!(!QuorumRule::AtLeastTwoThirds.meets(0, 0));
    assert!(!QuorumRule::StrictTwoThirds.meets(2, 3));
    assert!(QuorumRule::AtLeastTwoThirds.meets(2, 3));
    assert!(QuorumRule::StrictTwoThirds.meets(201, 300));
    assert!(!QuorumRule::StrictTwoThirds.meets(200, 300));
    assert!(QuorumRule::AtLeastTwoThirds.meets(200, 300));
    assert!(!QuorumRule::AtLeastTwoThirds.meets(199, 300));
    // Extreme u64::MAX weights across 3 validators & full u128::MAX overflow immunity!
    let w = u128::from(u64::MAX);
    assert!(!QuorumRule::StrictTwoThirds.meets(2 * w, 3 * w));
    assert!(QuorumRule::AtLeastTwoThirds.meets(2 * w, 3 * w));
    assert!(QuorumRule::StrictTwoThirds.meets(2 * w + 1, 3 * w));

    // Exact u128::MAX boundary tests (u128::MAX = 3 * q with r = 0).
    let q_max = u128::MAX / 3;
    assert!(!QuorumRule::AtLeastTwoThirds.meets(q_max + 1, u128::MAX), "33.4% stake must NOT meet 2/3");
    assert!(!QuorumRule::StrictTwoThirds.meets(q_max + 1, u128::MAX));
    assert!(QuorumRule::AtLeastTwoThirds.meets(2 * q_max, u128::MAX));
    assert!(!QuorumRule::StrictTwoThirds.meets(2 * q_max, u128::MAX));
    assert!(QuorumRule::StrictTwoThirds.meets(2 * q_max + 1, u128::MAX));
    assert!(QuorumRule::StrictTwoThirds.meets(u128::MAX, u128::MAX), "100% stake at u128::MAX must pass");
    assert!(QuorumRule::AtLeastTwoThirds.meets(u128::MAX, u128::MAX));
    // Neighbors u128::MAX - 1 (r = 2) and u128::MAX - 2 (r = 1).
    let t_r2 = u128::MAX - 1;
    let q_r2 = t_r2 / 3;
    assert!(!QuorumRule::AtLeastTwoThirds.meets(2 * q_r2 + 1, t_r2));
    assert!(QuorumRule::AtLeastTwoThirds.meets(2 * q_r2 + 2, t_r2));
    assert!(QuorumRule::StrictTwoThirds.meets(2 * q_r2 + 2, t_r2));
    let t_r1 = u128::MAX - 2;
    let q_r1 = t_r1 / 3;
    assert!(!QuorumRule::AtLeastTwoThirds.meets(2 * q_r1, t_r1));
    assert!(QuorumRule::AtLeastTwoThirds.meets(2 * q_r1 + 1, t_r1));
    assert!(QuorumRule::StrictTwoThirds.meets(2 * q_r1 + 1, t_r1));
    // Shape::height out-of-range layer index returns 0 without panicking.
    assert_eq!(Shape::VOLATILE_10_10_14.height(3), 0);
    assert_eq!(Shape::VOLATILE_10_10_14.height(4), 0);
    assert_eq!(Shape::VOLATILE_10_10_14.height(99), 0);

    // 2. Real signature quorum tests with dual-direction short-circuit proofs
    let kats = load_kats();
    let kv = &kats[5]; // volatile_10_10_14_canon
    let good_id = SignetId::from_bytes(kv.vk);
    let mut bad_sig = kv.sig.clone();
    bad_sig[100] ^= 0x01;

    // 6 validators with weights [50, 30, 5, 5, 5, 5] (total = 100)
    let validators = [
        ValidatorKey::new(good_id, 50),
        ValidatorKey::new(good_id, 30),
        ValidatorKey::new(good_id, 5),
        ValidatorKey::new(good_id, 5),
        ValidatorKey::new(good_id, 5),
        ValidatorKey::new(good_id, 5),
    ];

    // 2a. Short-circuit ACCEPT: all 6 submit valid sigs (given in ascending weight order to prove sorting!)
    #[cfg(feature = "std")]
    {
        let subs_all_good: Vec<ValidatorSig<'_>> = (0..6).rev().map(|i| ValidatorSig { validator_index: i, sig: &kv.sig }).collect();
        let out = verify_quorum(&validators, &subs_all_good, &kv.ctx, &kv.msg, QuorumRule::StrictTwoThirds);
        assert!(out.accepted);
        assert_eq!(out.valid_weight, 80);
        assert_eq!(out.verified_valid, 2, "must short-circuit accept after top 2 validators (50+30=80 > 66.67)");
        assert_eq!(out.skipped_short_circuit, 4);

        // 2b. Short-circuit REJECT: top validator (weight 50) fails -> remaining 50 <= 66.67 -> skip 5!
        let subs_top_bad = [
            ValidatorSig { validator_index: 5, sig: &kv.sig },
            ValidatorSig { validator_index: 4, sig: &kv.sig },
            ValidatorSig { validator_index: 3, sig: &kv.sig },
            ValidatorSig { validator_index: 2, sig: &kv.sig },
            ValidatorSig { validator_index: 1, sig: &kv.sig },
            ValidatorSig { validator_index: 0, sig: &bad_sig },
        ];
        let out = verify_quorum(&validators, &subs_top_bad, &kv.ctx, &kv.msg, QuorumRule::StrictTwoThirds);
        assert!(!out.accepted);
        assert_eq!(out.valid_weight, 0);
        assert_eq!(out.verified_invalid, 1, "must short-circuit reject after top validator (w=50) fails");
        assert_eq!(out.skipped_short_circuit, 5);

        // 2b2. Multi-step reject: weights [25, 25, 20, 10, 10, 10]; top 2 fail -> 50 lost -> skip 4!
        let v_eq = [
            ValidatorKey::new(good_id, 25),
            ValidatorKey::new(good_id, 25),
            ValidatorKey::new(good_id, 20),
            ValidatorKey::new(good_id, 10),
            ValidatorKey::new(good_id, 10),
            ValidatorKey::new(good_id, 10),
        ];
        let subs_2bad = [
            ValidatorSig { validator_index: 0, sig: &bad_sig },
            ValidatorSig { validator_index: 1, sig: &bad_sig },
            ValidatorSig { validator_index: 2, sig: &kv.sig },
            ValidatorSig { validator_index: 3, sig: &kv.sig },
            ValidatorSig { validator_index: 4, sig: &kv.sig },
            ValidatorSig { validator_index: 5, sig: &kv.sig },
        ];
        let out2 = verify_quorum(&v_eq, &subs_2bad, &kv.ctx, &kv.msg, QuorumRule::StrictTwoThirds);
        assert!(!out2.accepted);
        assert_eq!(out2.verified_invalid, 2);
        assert_eq!(out2.skipped_short_circuit, 4);

        // 2c. Duplicate validator attack & upfront pre-screen reject with ZERO hashes!
        let subs_dup = [
            ValidatorSig { validator_index: 0, sig: &kv.sig },
            ValidatorSig { validator_index: 0, sig: &kv.sig },    // duplicate!
            ValidatorSig { validator_index: 99, sig: &kv.sig },   // OOB!
            ValidatorSig { validator_index: 1, sig: &[0u8; 10] }, // malformed header!
        ];
        let out = verify_quorum(&validators, &subs_dup, &kv.ctx, &kv.msg, QuorumRule::StrictTwoThirds);
        assert!(!out.accepted);
        assert_eq!(out.rejected_prescreen, 3);
        assert_eq!(out.verified_valid, 0, "remaining weight 50 <= 66.67 must short-circuit BEFORE hashing!");
        assert_eq!(out.skipped_short_circuit, 1);

        // 2c2. Exhaustive brute-force oracle equivalence across all 2^6 = 64 valid/invalid bitmasks!
        for mask in 0u8..64u8 {
            let subs: Vec<ValidatorSig<'_>> =
                (0..6).map(|i| ValidatorSig { validator_index: i, sig: if ((mask >> i) & 1) != 0 { &kv.sig } else { &bad_sig } }).collect();
            let oracle_valid: u128 = (0..6).filter(|&i| ((mask >> i) & 1) != 0).map(|i| u128::from(v_eq[i].weight)).sum();
            for rule in [QuorumRule::StrictTwoThirds, QuorumRule::AtLeastTwoThirds] {
                let want = rule.meets(oracle_valid, 100);
                let got_std = verify_quorum(&v_eq, &subs, &kv.ctx, &kv.msg, rule);
                let mut seen6 = [false; 6];
                let got_na = verify_quorum_no_alloc(&v_eq, &subs, &kv.ctx, &kv.msg, rule, &mut seen6);
                assert_eq!(got_std.accepted, want, "std oracle mismatch mask={mask:#08b} rule={rule:?}");
                assert_eq!(got_na.accepted, want, "no_alloc oracle mismatch mask={mask:#08b} rule={rule:?}");
            }
        }
    }
    let _ = &validators;

    // 2d. Exact boundary: 200 / 300 (StrictTwoThirds rejects, AtLeastTwoThirds accepts) — both std & no_alloc!
    let v3 = [ValidatorKey::new(good_id, 100), ValidatorKey::new(good_id, 100), ValidatorKey::new(good_id, 100)];
    let s2 = [ValidatorSig { validator_index: 0, sig: &kv.sig }, ValidatorSig { validator_index: 1, sig: &kv.sig }];
    let mut seen = [false; 3];
    let no_alloc_strict = verify_quorum_no_alloc(&v3, &s2, &kv.ctx, &kv.msg, QuorumRule::StrictTwoThirds, &mut seen);
    assert!(!no_alloc_strict.accepted);
    assert_eq!(no_alloc_strict.verified_valid, 0, "200/300 cannot meet StrictTwoThirds -> 0 hashes!");
    let no_alloc_atleast = verify_quorum_no_alloc(&v3, &s2, &kv.ctx, &kv.msg, QuorumRule::AtLeastTwoThirds, &mut seen);
    assert!(no_alloc_atleast.accepted);
    assert_eq!(no_alloc_atleast.valid_weight, 200);
    #[cfg(feature = "std")]
    {
        assert!(!verify_quorum(&v3, &s2, &kv.ctx, &kv.msg, QuorumRule::StrictTwoThirds).accepted);
        assert!(verify_quorum(&v3, &s2, &kv.ctx, &kv.msg, QuorumRule::AtLeastTwoThirds).accepted);
    }

    // 2f. Uniform first-encounter duplicate-validator semantics: a malformed-header first
    //     submission marks validator 0 as seen so a later genuine submission for validator 0 is
    //     dropped consistently in both `verify_quorum` and `verify_quorum_no_alloc`.
    let dup_malformed_first = [
        ValidatorSig { validator_index: 0, sig: &[0u8; 4] },
        ValidatorSig { validator_index: 0, sig: &kv.sig },
        ValidatorSig { validator_index: 1, sig: &kv.sig },
    ];
    let mut seen3 = [false; 3];
    let out_na = verify_quorum_no_alloc(&v3, &dup_malformed_first, &kv.ctx, &kv.msg, QuorumRule::AtLeastTwoThirds, &mut seen3);
    assert!(!out_na.accepted);
    assert_eq!(out_na.rejected_prescreen, 2, "both malformed first entry and duplicate second entry rejected");
    #[cfg(feature = "std")]
    {
        let out_std = verify_quorum(&v3, &dup_malformed_first, &kv.ctx, &kv.msg, QuorumRule::AtLeastTwoThirds);
        assert!(!out_std.accepted);
        assert_eq!(out_std.rejected_prescreen, 2);
    }

    // 2e. verify_batch across 20 valid sigs + 1 tampered sig
    let batch20: Vec<(SignetId, &[u8])> = (0..20).map(|_| (good_id, kv.sig.as_slice())).collect();
    assert!(verify_batch(&batch20, &kv.ctx, &kv.msg));
    let mut bad_batch = batch20.clone();
    bad_batch[17].1 = bad_sig.as_slice();
    assert!(!verify_batch(&bad_batch, &kv.ctx, &kv.msg));
}
