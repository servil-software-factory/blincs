//! Exhaustive boundary-length differential parity tests between `Blake3ServilBackend`
//! and `ServilStreamHasher` across every framing, chunk, slab, and tree boundary.

use blincs_verify::__internal::{Blake3ServilBackend, ServilStreamHasher, StreamHasher, hash_d_msg_framed_with};
use blincs_verify::initialize;

#[test]
fn framed_d_msg_matches_stream_hasher_across_all_boundaries() {
    initialize();
    let key = [0x5Au8; 32];
    let ctx_lens = [0usize, 1, 12, 61, 62, 63, 64, 65, 127, 255];
    let msg_lens = [
        0usize, 1, 2, 32, 61, 62, 63, 64, 65, 128, 767, 768, 1021, 1022, 1023, 1024, 1025, 2047, 2048, 2049, 8192, 16383, 16384, 16385, 65536, 130048, 131070,
        131072, 131073, 132096, 262144, 263168, 1048576,
    ];

    let max_msg = *msg_lens.iter().max().unwrap();
    let msg_buf: Vec<u8> = (0..max_msg).map(|i| (i.wrapping_mul(131).wrapping_add(17) & 0xFF) as u8).collect();
    let ctx_buf: Vec<u8> = (0..255usize).map(|i| (i.wrapping_mul(37).wrapping_add(3) & 0xFF) as u8).collect();

    for &cl in &ctx_lens {
        let ctx = &ctx_buf[..cl];
        for &ml in &msg_lens {
            // Only test huge lengths with representative ctx lengths to keep test fast (~0.2s).
            if ml > 20_000 && !(cl == 0 || cl == 12 || cl == 255) {
                continue;
            }
            let msg = &msg_buf[..ml];
            let mut h = ServilStreamHasher::new_keyed(&key);
            h.update(&[0x00, cl as u8]);
            h.update(ctx);
            h.update(msg);
            let expected = h.finalize();
            let fast = hash_d_msg_framed_with::<Blake3ServilBackend>(&key, ctx, msg);
            assert_eq!(fast, expected, "Blake3ServilBackend mismatch at ctx={cl}, msg={ml}");
        }
    }
}

#[test]
fn default_stream_hasher_matches_one_shot_across_arbitrary_splits() {
    initialize();
    let key = [0xA7u8; 32];
    let lens = [0usize, 1, 63, 64, 65, 127, 128, 1023, 1024, 1025, 2047, 2048, 2049, 3072, 4096, 4097, 8192, 16385];
    let max_len = *lens.iter().max().unwrap();
    let data: Vec<u8> = (0..max_len).map(|i| (i.wrapping_mul(197).wrapping_add(53) & 0xFF) as u8).collect();
    let chunk_patterns: &[&[usize]] = &[&[1], &[7, 13, 64, 0, 1024, 3], &[63, 1, 65, 959, 1, 1024], &[1024], &[4096]];

    for &len in &lens {
        let msg = &data[..len];
        let mut h_one = ServilStreamHasher::new_keyed(&key);
        h_one.update(msg);
        let expected = h_one.finalize();

        for &pat in chunk_patterns {
            let mut hd = ServilStreamHasher::new_keyed(&key);
            let mut pos = 0usize;
            let mut pi = 0usize;
            while pos < len {
                let step = pat[pi % pat.len()].min(len - pos);
                hd.update(&msg[pos..pos + step]);
                pos += step;
                pi += 1;
            }
            hd.update(&[]);
            assert_eq!(hd.finalize(), expected, "ServilStreamHasher mismatch at len={len}, pat={pat:?}");
        }
    }
}
