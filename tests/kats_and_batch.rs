use blincs_verify::__internal::BASE_HEADER_LEN;
use blincs_verify::{InvalidShape, Shape, SigSpan, VerifyError, VerifyingKey, initialize, verify_batch};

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
            ctx: from_hex(&field("ctx")),
            msg: from_hex(&field("msg")),
            vk: from_hex(&field("vk")).try_into().unwrap(),
            sig: from_hex(&field("sig")),
        });
    }
    assert_eq!(out.len(), 6, "expected all 6 Option 3 + Design X KATs");
    out
}

#[test]
fn verify_all_six_canonical_option3_designx_kats_slice_and_stream() {
    initialize();
    let kats = load_kats();
    for k in &kats {
        let shape = Shape::from_bytes(k.shape4).expect("valid KAT shape4");
        assert_eq!(k.sig.len(), shape.sig_len(), "sig_len mismatch for {}", k.name);
        let vk = VerifyingKey::from_bytes(k.vk);
        assert_eq!(VerifyingKey::try_from(k.vk.as_slice()), Ok(vk));
        assert_eq!(vk.as_bytes(), &k.vk);

        // 1. Slice verification
        vk.verify(&k.ctx, &k.msg, &k.sig).unwrap_or_else(|e| panic!("KAT {} failed slice verify: {e}", k.name));

        // 2. Streaming verification across multiple chunk sizes (1 B, 7 B, 64 B)
        for chunk_sz in [1usize, 7, 64] {
            let mut verifier = vk.verifier(&k.ctx, &k.sig).unwrap();
            for chunk in k.msg.chunks(chunk_sz) {
                verifier.update(chunk);
            }
            verifier.verify().unwrap_or_else(|e| panic!("KAT {} failed streaming (chunk={chunk_sz}): {e}", k.name));
        }

        // 3. Bit-flip negative controls across header, FORS, WOTS, HT, VK, ctx, msg (slice + stream)
        for off in [0usize, 4, 40, BASE_HEADER_LEN, BASE_HEADER_LEN + 200, k.sig.len() - 1] {
            let mut bad = k.sig.clone();
            bad[off] ^= 0x01;
            assert!(vk.verify(&k.ctx, &k.msg, &bad).is_err(), "bit flip at {off} must fail ({})", k.name);
        }
        let mut bad_vk = k.vk;
        bad_vk[23] ^= 0x80;
        assert_eq!(VerifyingKey::from_bytes(bad_vk).verify(&k.ctx, &k.msg, &k.sig), Err(VerifyError::InvalidSignature));
        let mut bad_msg = k.msg.clone();
        bad_msg[0] ^= 0x01;
        assert_eq!(vk.verify(&k.ctx, &bad_msg, &k.sig), Err(VerifyError::InvalidSignature));
        let mut bad_stream = vk.verifier(&k.ctx, &k.sig).unwrap();
        bad_stream.update(&bad_msg);
        assert_eq!(bad_stream.verify(), Err(VerifyError::InvalidSignature));
        let mut bad_ctx = k.ctx.clone();
        bad_ctx.push(0x00);
        assert_eq!(vk.verify(&bad_ctx, &k.msg, &k.sig), Err(VerifyError::InvalidSignature));
    }
}

#[test]
fn shape4_and_header_upfront_negative_controls() {
    initialize();
    assert_eq!(Shape::from_bytes(0x0000_0000u32.to_le_bytes()), Err(InvalidShape::UnsupportedVersion(0)));
    assert_eq!(Shape::from_bytes(0x1000_0000u32.to_le_bytes()), Err(InvalidShape::UnsupportedVersion(2)));
    assert_eq!(Shape::new(&[4, 3]), Err(InvalidShape::InvalidTotalHeight(7)));
    assert_eq!(Shape::new(&[20, 20, 7]), Err(InvalidShape::InvalidTotalHeight(47)));
    assert_eq!(Shape::new(&[41]), Err(InvalidShape::InvalidLayerHeight));
    assert_eq!(Shape::DEFAULT.height(2), 0);
    assert_eq!(Shape::DEFAULT.height(99), 0);
    assert_eq!(Shape::EMBEDDED.height(2), 0);
    assert_eq!(Shape::EMBEDDED.height(99), 0);

    // Bit 26 (retired has_e_hi) is reserved-zero for every geometry.
    for raw_u32 in [0x0c00_0d49u32, 0x0c03_8a2au32, 0x0c03_884au32, 0x0ca2_494bu32] {
        assert_eq!(Shape::from_bytes(raw_u32.to_le_bytes()), Err(InvalidShape::ReservedBits));
    }
    assert!(VerifyingKey::try_from(&[0u8; 23][..]).is_err());
    assert!(VerifyingKey::try_from(&[0u8; 25][..]).is_err());
    let kats = load_kats();
    let k = &kats[5];
    let vk = VerifyingKey::from_bytes(k.vk);
    assert_eq!(vk.verify(&[0u8; 256], &k.msg, &k.sig), Err(VerifyError::ContextTooLong));

    // Legacy 72 B extended-header signature with bit 26 set fails upfront as InvalidHeader.
    let k40 = &kats[3];
    let mut bad_bit26 = Vec::with_capacity(k40.sig.len() + 4);
    let mut s4_bit26 = k40.shape4;
    s4_bit26[3] |= 0x04;
    bad_bit26.extend_from_slice(&s4_bit26);
    bad_bit26.extend_from_slice(&0u32.to_le_bytes());
    bad_bit26.extend_from_slice(&k40.sig[4..]);
    assert_eq!(VerifyingKey::from_bytes(k40.vk).verify(&k40.ctx, &k40.msg, &bad_bit26), Err(VerifyError::InvalidHeader));

    // Exact-length 68 B signature with bit 26 set also fails upfront as InvalidHeader.
    let mut bad_same_len = k40.sig.clone();
    bad_same_len[3] |= 0x04;
    assert_eq!(VerifyingKey::from_bytes(k40.vk).verify(&k40.ctx, &k40.msg, &bad_same_len), Err(VerifyError::InvalidHeader));
}

#[test]
fn verify_batch_per_signature_verdicts_and_edge_cases() {
    initialize();
    let kats = load_kats();
    let kv = &kats[0];
    let good_vk = VerifyingKey::from_bytes(kv.vk);
    let other_vk = VerifyingKey::from_bytes(kats[1].vk);
    let mut bad_sig = kv.sig.clone();
    *bad_sig.last_mut().unwrap() ^= 0x01;

    let mut blob = Vec::new();
    let off_good = blob.len();
    blob.extend_from_slice(&kv.sig);
    let off_bad = blob.len();
    blob.extend_from_slice(&bad_sig);
    let off_junk = blob.len();
    blob.extend_from_slice(&[0u8; 4]);

    let span_good = SigSpan::new(off_good, kv.sig.len());
    let span_bad = SigSpan::new(off_bad, bad_sig.len());
    let span_junk = SigSpan::new(off_junk, 4);
    let span_oob = SigSpan::new(blob.len() + 1, 10);
    let span_overflow = SigSpan::new(usize::MAX - 2, 10);

    // 1. Mixed valid/invalid mask: all 6 entries evaluated accurately and independently.
    let keys = [good_vk, good_vk, other_vk, good_vk, good_vk, good_vk];
    let spans = [span_good, span_bad, span_good, span_junk, span_oob, span_overflow];
    let mut verdicts = [true; 6];
    assert_eq!(verify_batch(&keys, &spans, &blob, &kv.ctx, &kv.msg, &mut verdicts), 1);
    assert_eq!(verdicts, [true, false, false, false, false, false]);

    // 2. All-valid batch of 20 signatures.
    let keys20 = [good_vk; 20];
    let spans20 = [span_good; 20];
    let mut out20 = [false; 20];
    assert_eq!(verify_batch(&keys20, &spans20, &blob, &kv.ctx, &kv.msg, &mut out20), 20);
    assert!(out20.iter().all(|&v| v));

    // 3. Single tampered element in batch of 20.
    let mut spans20_bad = spans20;
    spans20_bad[17] = span_bad;
    assert_eq!(verify_batch(&keys20, &spans20_bad, &blob, &kv.ctx, &kv.msg, &mut out20), 19);
    for (i, &v) in out20.iter().enumerate() {
        assert_eq!(v, i != 17);
    }

    // 4. Context > 255 B fails closed and zeroes out_valid.
    let mut out2 = [true; 2];
    assert_eq!(verify_batch(&[good_vk; 2], &[span_good; 2], &blob, &[0u8; 256], &kv.msg, &mut out2), 0);
    assert_eq!(out2, [false, false]);

    // 5. Length mismatch fails closed and zeroes out_valid.
    let mut out3 = [true; 3];
    assert_eq!(verify_batch(&[good_vk; 2], &[span_good; 2], &blob, &kv.ctx, &kv.msg, &mut out3), 0);
    assert_eq!(out3, [false, false, false]);

    // 6. Empty batch returns 0 cleanly.
    assert_eq!(verify_batch(&[], &[], &blob, &kv.ctx, &kv.msg, &mut []), 0);
}
