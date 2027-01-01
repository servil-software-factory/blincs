//! `#![no_std]` zero-alloc compatibility smoke test for `CompactSigningKey` (Official Embedded
//! `[9, 13]`) and `VerifyingKey`.

use blincs::{COMPACT_CACHE_LEN, CompactSigningKey, EMBEDDED_SIG_LEN, InvalidCache, InvalidCoreSecret, Shape, VerifyingKey, initialize, pack_core_secret};

#[test]
fn no_std_compact_signing_key_roundtrip() {
    initialize();
    let entropy = [0x42u8; 32];
    let trng_entropy = [0x77u8; 32];
    let ctx = b"vnext-canon";
    let msg = b"BLINCS Embedded [9,13] canonical KAT";
    let cs = pack_core_secret(Shape::EMBEDDED, &entropy);
    let sk = CompactSigningKey::from_core_secret(&cs).unwrap();
    assert_eq!(sk.core_secret(), &cs);
    assert_eq!(sk.shape(), Shape::EMBEDDED);
    assert_eq!(CompactSigningKey::from_embedded_entropy(&entropy).verifying_key(), sk.verifying_key());

    // CompactSigningKey rejects non-Embedded core secrets cleanly.
    let default_cs = pack_core_secret(Shape::DEFAULT, &entropy);
    assert_eq!(CompactSigningKey::from_core_secret(&default_cs).err(), Some(InvalidCoreSecret::UnsupportedShape(Shape::DEFAULT)));

    let vk: VerifyingKey = sk.verifying_key();
    let want_vk: [u8; 24] =
        [0xcf, 0x1f, 0x7b, 0x7a, 0x95, 0x5d, 0x16, 0xa0, 0xfe, 0x4a, 0xd7, 0xe2, 0xe6, 0x93, 0x1c, 0x4c, 0x90, 0x3b, 0xce, 0x66, 0xa8, 0xde, 0x48, 0xfb];
    assert_eq!(vk.as_bytes(), &want_vk);
    assert_eq!(VerifyingKey::try_from(want_vk.as_slice()), Ok(vk));

    let cache = sk.cache_bytes();
    assert_eq!(cache.len(), COMPACT_CACHE_LEN);
    assert_eq!(cache.len(), 2048);
    let restored = CompactSigningKey::from_core_secret_and_cache(&cs, vk, &cache).unwrap();
    let mut bad_first = cache;
    bad_first[0] ^= 0x80;
    assert_eq!(CompactSigningKey::from_core_secret_and_cache(&cs, vk, &bad_first).err(), Some(InvalidCache));
    let mut bad_last = cache;
    bad_last[127 * 16] ^= 0x01;
    assert_eq!(CompactSigningKey::from_core_secret_and_cache(&cs, vk, &bad_last).err(), Some(InvalidCache));
    let mut wrong_vk_bytes = *vk.as_bytes();
    wrong_vk_bytes[0] ^= 0x01;
    assert_eq!(CompactSigningKey::from_core_secret_and_cache(&cs, VerifyingKey::from_bytes(wrong_vk_bytes), &cache).err(), Some(InvalidCache));

    let mut sig = [0u8; EMBEDDED_SIG_LEN];
    restored.sign_into(&trng_entropy, ctx, msg, &mut sig);
    vk.verify(ctx, msg, &sig).unwrap();
}
