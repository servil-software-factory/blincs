//! Private, ordinary downstream clients. Do not modify either dependency.
//! The two functions differ deliberately: the standalone verifier does not
//! have a separate `Imprint` type, just an exact-size signature parameter.
#![forbid(unsafe_code)]

pub fn host(k: &[u8], m: &[u8], s: &[u8]) -> bool {
    let Ok(id) = blincs::SignetId::try_from(k) else {
        return false;
    };
    let Ok(sig) = blincs::Imprint::try_from(s) else {
        return false;
    };
    matches!(id.verify(m, &sig), Ok(()))
}

pub fn standalone(k: &[u8], m: &[u8], s: &[u8]) -> bool {
    let Ok(id) = blincs_verify::SignetId::try_from(k) else {
        return false;
    };
    let Ok(sig) = <&[u8; 6656]>::try_from(s) else {
        return false;
    };
    matches!(id.verify(m, sig), Ok(()))
}

pub fn host_bytes(id: &blincs::SignetId, y: &blincs::Imprint) -> ([u8; 48], [u8; 6656]) {
    (*id.as_bytes(), *y.as_bytes())
}

pub fn standalone_bytes(id: &blincs_verify::SignetId) -> [u8; 48] {
    *id.as_bytes()
}

pub fn same(hash: blake3_servil_core::Hash, b: &[u8; 32]) -> bool {
    hash == *b
}

/// Compare the presented key with an independently authenticated key.
pub fn pinned_host(anchor: &blincs::SignetId, k: &[u8], m: &[u8], s: &[u8]) -> bool {
    let Ok(id) = blincs::SignetId::try_from(k) else {
        return false;
    };
    if id == *anchor {
        let Ok(sig) = blincs::Imprint::try_from(s) else {
            return false;
        };
        matches!(id.verify(m, &sig), Ok(()))
    } else {
        false
    }
}

pub fn pinned_standalone(anchor: &blincs_verify::SignetId, k: &[u8], m: &[u8], s: &[u8]) -> bool {
    let Ok(id) = blincs_verify::SignetId::try_from(k) else {
        return false;
    };
    if id == *anchor {
        let Ok(sig) = <&[u8; 6656]>::try_from(s) else {
            return false;
        };
        matches!(id.verify(m, sig), Ok(()))
    } else {
        false
    }
}
