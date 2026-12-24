//! Option 3 message framing (`ctxFrame`), 3-call `Hedged-1-NMAC` (`HPRF`), and 3-call `H_MSG`
//! for both contiguous slices and two-pass streaming producers.

use crate::ImprintError;
use crate::engine::Dispatch;
use crate::params::{MAX_CTX_LEN, SALT_LEN, SIGNET_ID_LEN, SecretKey, ct_eq_32, derive_k_msg, derive_x, hash_d_msg_slice};
use blake3_servil_core::Mode;
use blake3_servil_core::convenience::Hasher;
use blincs_verify::__internal::ParsedHeader;

/// Compute `(R, D_msg, X)` in one slice pass (`has_e_hi = false`, `e_hi = 0`).
pub(crate) fn prepare_sign_slice(
    sk: &SecretKey,
    vk: &[u8; SIGNET_ID_LEN],
    opt_rand: &[u8; SALT_LEN],
    ctx: &[u8],
    message: &[u8],
) -> ([u8; SALT_LEN], [u8; 32], [u8; 32]) {
    assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
    let r = sk.derive_salt_slice(opt_rand, ctx, message);
    let pub_oc = sk.pub_engine(Dispatch::OnCore);
    let hdr = ParsedHeader { shape: sk.shape(), e_hi: 0, hdr_len: sk.shape().header_len(), p: *sk.public_seed(), r };
    let k_msg = derive_k_msg(pub_oc.hasher(), vk, &hdr);
    let d_msg = hash_d_msg_slice(&k_msg, ctx, message);
    let x = derive_x(pub_oc.hasher(), &d_msg, &r);
    (r, d_msg, x)
}

/// Compute `(R, D_msg, X)` over a streaming 2-pass producer, verifying identical byte count and
/// identical `D_salt` across pass 1 and pass 2 (fail-closed `ImprintError::StreamChanged`).
pub(crate) fn prepare_sign_stream<E>(
    sk: &SecretKey,
    vk: &[u8; SIGNET_ID_LEN],
    opt_rand: &[u8; SALT_LEN],
    ctx: &[u8],
    mut feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
) -> Result<([u8; SALT_LEN], [u8; 32], [u8; 32]), ImprintError<E>> {
    assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
    let k_in = sk.derive_k_in(opt_rand);
    let mut h_salt1 = Hasher::new(Mode::Keyed(&k_in), None);
    h_salt1.update(&[0u8; 8]);
    h_salt1.update(&[0x00, ctx.len() as u8]);
    h_salt1.update(ctx);
    let mut len1 = 0u64;
    feed(&mut |chunk| {
        len1 = len1.checked_add(chunk.len() as u64).expect("message length overflow");
        h_salt1.update(chunk);
    })
    .map_err(ImprintError::Producer)?;
    let d_salt1 = *h_salt1.finalize().as_bytes();
    let r = sk.finalize_salt(&d_salt1, opt_rand);

    let pub_oc = sk.pub_engine(Dispatch::OnCore);
    let hdr = ParsedHeader { shape: sk.shape(), e_hi: 0, hdr_len: sk.shape().header_len(), p: *sk.public_seed(), r };
    let k_msg = derive_k_msg(pub_oc.hasher(), vk, &hdr);
    let mut h_salt2 = Hasher::new(Mode::Keyed(&k_in), Some(len1 + 10 + ctx.len() as u64));
    h_salt2.update(&[0u8; 8]);
    h_salt2.update(&[0x00, ctx.len() as u8]);
    h_salt2.update(ctx);
    let mut h_msg = Hasher::new(Mode::Keyed(&k_msg), Some(len1 + 2 + ctx.len() as u64));
    h_msg.update(&[0x00, ctx.len() as u8]);
    h_msg.update(ctx);
    let mut len2 = 0u64;
    feed(&mut |chunk| {
        len2 = len2.checked_add(chunk.len() as u64).expect("message length overflow");
        h_salt2.update(chunk);
        h_msg.update(chunk);
    })
    .map_err(ImprintError::Producer)?;
    let d_salt2 = *h_salt2.finalize().as_bytes();
    if len1 != len2 || !ct_eq_32(&d_salt1, &d_salt2) {
        return Err(ImprintError::StreamChanged);
    }
    let d_msg = *h_msg.finalize().as_bytes();
    let x = derive_x(pub_oc.hasher(), &d_msg, &r);
    Ok((r, d_msg, x))
}
