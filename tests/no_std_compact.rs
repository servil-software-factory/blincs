//! `#![no_std]` zero-alloc compatibility smoke test for `CompactSigningKey` and `VerifyingKey`.

use blincs::{CompactSigningKey, VOLATILE_SIG_LEN, VerifyingKey};

#[test]
fn no_std_compact_signing_key_roundtrip() {
    let seed = [0x42u8; 32];
    let opt_rand = [0x77u8; 32];
    let ctx = b"vnext-canon";
    let msg = b"BLINCS vNext Option 3 Volatile [10,10,14] canonical KAT";
    let sk = CompactSigningKey::from_seed(&seed);
    let vk: VerifyingKey = sk.verifying_key();
    assert_eq!(vk.to_string(), "uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra");
    assert_eq!("uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra".parse::<VerifyingKey>().unwrap(), vk);
    let mut sig = [0u8; VOLATILE_SIG_LEN];
    sk.sign_into(&opt_rand, ctx, msg, &mut sig);
    vk.verify(ctx, msg, &sig).unwrap();
}
