//! Native cross-check for the two private downstream clients. Only public
//! KAT material is involved. In particular, change the trusted pin while
//! leaving a perfectly valid key, message and signature on the wire.
#![forbid(unsafe_code)]

use consumer::{host, pinned_host, pinned_standalone, standalone};

fn check(key: &[u8; 48], message: &[u8], signature: &[u8; 6656]) {
    let desktop = blincs::SignetId::from_bytes(key);
    let small = blincs_verify::SignetId::from_bytes(key);
    assert!(host(key, message, signature));
    assert!(standalone(key, message, signature));
    assert!(pinned_host(&desktop, key, message, signature));
    assert!(pinned_standalone(&small, key, message, signature));
    for bit in 0..384 {
        let mut other = *key;
        other[bit / 8] ^= 1 << (bit % 8);
        let a = blincs::SignetId::from_bytes(&other);
        let b = blincs_verify::SignetId::from_bytes(&other);
        assert_ne!(a, desktop, "host bit {bit}");
        assert_ne!(b, small, "standalone bit {bit}");
        assert!(!pinned_host(&a, key, message, signature), "host pin {bit}");
        assert!(!pinned_standalone(&b, key, message, signature), "standalone pin {bit}");
    }
    let reject = |k: &[u8], m: &[u8], s: &[u8]| {
        assert!(!pinned_host(&desktop, k, m, s));
        assert!(!pinned_standalone(&small, k, m, s));
    };
    reject(&key[..47], message, signature);
    reject(&[key.as_slice(), &[0]].concat(), message, signature);
    reject(key, message, &signature[..6655]);
    reject(key, message, &[signature.as_slice(), &[0]].concat());
    let mut damaged = *signature;
    damaged[6655] ^= 1;
    reject(key, message, &damaged);
    reject(key, &[message, &[0]].concat(), signature);
}

fn main() {
    let key = include_bytes!("key");
    check(key, include_bytes!("msg0"), include_bytes!("sig0"));
    check(key, include_bytes!("msg1"), include_bytes!("sig1"));
    check(key, include_bytes!("msg2"), include_bytes!("sig2"));
    println!("3 vectors, 384 single-bit pin changes each, both clients");
}
