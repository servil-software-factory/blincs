//! `#![no_std]` zero-alloc compatibility smoke test for `CompactSignet` and `SignetId`.

use blincs::{CompactSignet, SignetId, VOLATILE_SIG_LEN};

#[test]
fn no_std_compact_signet_roundtrip() {
    let seed = [0x42u8; 32];
    let opt_rand = [0x77u8; 32];
    let ctx = b"vnext-canon";
    let msg = b"BLINCS vNext Option 3 Volatile [10,10,14] canonical KAT";
    let signer = CompactSignet::from_seed(&seed);
    let id: SignetId = signer.id();
    assert_eq!(id.to_string(), "uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra");
    let mut sig = [0u8; VOLATILE_SIG_LEN];
    signer.sign_into(&opt_rand, ctx, msg, &mut sig);
    id.verify(ctx, msg, &sig).unwrap();
}
