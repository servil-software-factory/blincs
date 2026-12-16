//! Host-only cross-check of the no-default-features library, using only
//! public test vectors. Production hedges must be fresh on each attempt.
#![forbid(unsafe_code)]

use blincs::{CompactSignet, SeedIdMismatch, SignetId, TOP_CACHE_SLOTS};
use std::cell::Cell;

type Cache = [[u8; 16]; TOP_CACHE_SLOTS];

// Build both receivers from the public bytes. Use the published packet,
// not a second signer, for these independent rejection tests.
fn receive(key: &[u8; 48], msg: &[u8], wire: &[u8; 6656]) {
    let bare = SignetId::from_bytes(key);
    let standalone = blincs_verify::SignetId::from_bytes(key);
    let test = |m: &[u8], y: &[u8; 6656], accept| {
        assert_eq!(bare.verify_bytes(m, y).is_ok(), accept);
        assert_eq!(standalone.verify(m, y).is_ok(), accept);
    };
    test(msg, wire, true);
    let mut changed = *wire;
    for bit in 0..256 {
        changed[bit / 8] ^= 1 << (bit % 8);
        test(msg, &changed, false);
        changed[bit / 8] ^= 1 << (bit % 8);
    }
    let mut other = msg.to_vec();
    other.push(0);
    test(&other, wire, false);
}

fn check(signer: &CompactSignet, cache: &Cache, msg: &[u8], hedge: &[u8; 32], slot: &[u8; 4], expected: &[u8; 6656]) {
    // The KAT's J, not an index observed from the implementation. The
    // lower layers use eight bits each, and the local subtree uses seven.
    let mut node = 128 + (u32::from_le_bytes(*slot) >> 23) as usize;
    let mut reads = [1; 9];
    reads[1] = node;
    for pos in &mut reads[2..] {
        *pos = node ^ 1;
        node /= 2;
    }
    assert_eq!(node, 1);
    for (i, &pos) in reads.iter().enumerate() {
        assert!((1..256).contains(&pos) && !reads[..i].contains(&pos));
    }
    let mut other = *cache;
    for (i, entry) in other.iter_mut().enumerate() {
        if !reads.contains(&i) {
            entry[0] ^= 1;
        }
    }
    let id = signer.id();
    receive(id.as_bytes(), msg, expected);
    let standalone = blincs_verify::SignetId::from_bytes(id.as_bytes());
    for memory in [cache, &other] {
        let mut out = [0xa5; 6656];
        let count = Cell::new(0);
        signer.imprint_into(
            hedge,
            msg,
            |pos| {
                let i = count.get();
                assert_eq!(pos, reads[i], "compact cache read {i}");
                count.set(i + 1);
                memory[pos]
            },
            &mut out,
        );
        assert_eq!(count.get(), 9);
        for (bytes, &pos) in out[6544..].chunks_exact(16).zip(&reads[2..]) {
            assert_eq!(bytes, memory[pos]);
        }
        assert!(out == *expected, "compact signature differs from the public vector");
        assert!(id.verify_bytes(msg, &out).is_ok());
        assert!(standalone.verify(msg, &out).is_ok());
    }
}

fn main() {
    let seed = include_bytes!("seed");
    let pk = include_bytes!("key");
    let id = SignetId::from_bytes(pk);
    let mut cache = [[0; 16]; TOP_CACHE_SLOTS];
    let mut seen = [false; TOP_CACHE_SLOTS];
    let built = CompactSignet::from_seed_with_cache_writer(seed, |slot, node| {
        assert!(slot > 0 && !seen[slot]);
        seen[slot] = true;
        cache[slot] = *node;
    });
    assert!(seen[1..].iter().all(|v| *v));
    assert_eq!(built.id().as_bytes(), pk);
    assert_eq!(cache[1], pk[32..]);
    let signer = CompactSignet::try_from_seed_and_id(seed, id).unwrap();
    assert_eq!(signer.id().as_bytes(), pk);
    assert_eq!(signer.seed(), seed);
    assert_eq!(CompactSignet::from_seed_and_id(seed, id).id().as_bytes(), pk);
    // Restoration checks the seed prefix, not the root. Never use a
    // deliberately altered identifier to sign.
    for bit in 0..384 {
        let mut presented = *pk;
        presented[bit / 8] ^= 1 << (bit % 8);
        let loaded = CompactSignet::try_from_seed_and_id(seed, SignetId::from_bytes(&presented));
        if bit < 256 {
            assert_eq!(loaded.err(), Some(SeedIdMismatch), "prefix bit {bit}");
        } else {
            let changed = loaded.unwrap();
            assert_eq!(changed.id().as_bytes(), &presented, "root bit {bit}");
            assert_eq!(changed.seed(), seed);
        }
    }
    check(&signer, &cache, include_bytes!("msg0"), include_bytes!("o0"), include_bytes!("j0"), include_bytes!("sig0"));
    check(&signer, &cache, include_bytes!("msg1"), include_bytes!("o1"), include_bytes!("j1"), include_bytes!("sig1"));
    check(&signer, &cache, include_bytes!("msg2"), include_bytes!("o2"), include_bytes!("j2"), include_bytes!("sig2"));
    println!("3 vectors, 384 single-bit identifier changes, 9 cache reads, 2 cache views, 256 salt bits and an extended message per vector, both receivers");
}
