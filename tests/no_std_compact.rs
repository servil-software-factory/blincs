//! `#![no_std]` zero-alloc compatibility smoke test for `CompactSigningKey` and `VerifyingKey`.

use blincs::{CompactSigningKey, InvalidCompactCache, VOLATILE_SIG_LEN, VerifyingKey};

#[test]
fn no_std_compact_signing_key_roundtrip() {
    blincs::initialize();
    let seed = [0x42u8; 32];
    let opt_rand = [0x77u8; 32];
    let ctx = b"vnext-canon";
    let msg = b"BLINCS vNext Option 3 Volatile [10,10,14] canonical KAT";
    let sk = CompactSigningKey::from_seed(&seed);
    let vk: VerifyingKey = sk.verifying_key();
    let want_vk: [u8; 24] =
        [0xa3, 0x8f, 0x5d, 0xb8, 0xa2, 0x81, 0x6f, 0xc4, 0x57, 0xd8, 0xc4, 0xc6, 0x36, 0xb9, 0xea, 0xdd, 0xdb, 0x23, 0x23, 0xa1, 0xfd, 0x7c, 0xf7, 0xc4];
    assert_eq!(vk.as_bytes(), &want_vk);
    assert_eq!(VerifyingKey::try_from(want_vk.as_slice()), Ok(vk));

    let cache = sk.cache_bytes();
    assert_eq!(cache.len(), blincs::COMPACT_CACHE_LEN);
    assert_eq!(cache.len(), 2048);
    let restored = CompactSigningKey::from_seed_and_cache(&seed, vk, &cache).unwrap();
    let mut bad_first = cache;
    bad_first[0] ^= 0x80;
    assert_eq!(CompactSigningKey::from_seed_and_cache(&seed, vk, &bad_first).err(), Some(InvalidCompactCache));
    let mut bad_last = cache;
    bad_last[127 * 16] ^= 0x01;
    assert_eq!(CompactSigningKey::from_seed_and_cache(&seed, vk, &bad_last).err(), Some(InvalidCompactCache));
    let mut wrong_vk_bytes = *vk.as_bytes();
    wrong_vk_bytes[0] ^= 0x01;
    assert_eq!(CompactSigningKey::from_seed_and_cache(&seed, VerifyingKey::from_bytes(wrong_vk_bytes), &cache).err(), Some(InvalidCompactCache));

    let mut sig = [0u8; VOLATILE_SIG_LEN];
    restored.sign_into(&opt_rand, ctx, msg, &mut sig);
    vk.verify(ctx, msg, &sig).unwrap();
}
