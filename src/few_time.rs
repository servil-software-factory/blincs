//! Unified binary `FORS` (`F2(11 x 2^12)`: `k = 11` trees, height `a = 12`, `4,096` leaves/tree,
//! `45,056` leaves total, `2,288` B global level-major wire payload) + 4-call `Fold11` (`4+4+3->3->1`).

#[cfg(feature = "std")]
use crate::params::{Blake3ServilBackend, FORS_SECTION_LEN, SigningWorkspace};
use crate::params::{FORS_A, FORS_K, FORS_T, N, SecretKey, SignBackend, fold11_with, pack_pair16, t_fors_leaf, t_fors_node, write_node16};

/// Host binary FORS signing over all `45,056` leaves using caller-owned `ws` (zero allocations,
/// zero `thread_local!`), writing the `2,288` B global level-major FORS wire section into
/// `fors_out` and returning `val_0 = Fold11(roots)`.
#[cfg(feature = "std")]
pub(crate) fn fors_sign_host(ws: &mut SigningWorkspace, sk: &SecretKey, j: u64, fors_idx: &[u16; FORS_K], fors_out: &mut [u8]) -> [u8; N] {
    assert_eq!(fors_out.len(), FORS_SECTION_LEN);
    let pub_bulk = sk.pub_bulk();
    let pub_oc = sk.pub_on_core();
    let mut roots = [[0u8; N]; FORS_K];

    let (buf_a, buf_b, top_ctrs) = ws.split_halves();
    // Phase 1: L2-hot per-tree PRF + LEAF + h=1..=5 (4,096 -> 128), ping-ponging `cur_buf` <-> `raw_buf`.
    let (raw_buf, top_a) = buf_a.split_at_mut(FORS_T);
    let top_a = &mut top_a[..FORS_K * 128];
    let cur_buf = &mut buf_b[..FORS_T];

    let mut i = 0usize;
    while i < FORS_K {
        let i_u8 = i as u8;
        let target = usize::from(fors_idx[i]);
        sk.fors_prf_range(true, j, i_u8, 0, raw_buf);
        pub_bulk.compress_chains_16_strided_trunc16(raw_buf, t_fors_leaf(j, i_u8, 0), 1, 1, cur_buf);

        // Emit leaf secret s_{J, i, x_i} at [16*i .. 16*(i+1)); `raw_buf` is now dead and serves as ping-pong partner.
        fors_out[i * N..(i + 1) * N].copy_from_slice(&raw_buf[target]);

        let mut stride = FORS_T;
        let mut h_parent = 1usize;
        while h_parent <= 5 {
            let np = stride / 2;
            let shift = h_parent - 1;
            let sib_idx = (target >> shift) ^ 1;
            let auth_off = FORS_K * N + (shift * FORS_K + i) * N;
            let base_ctr = t_fors_node(j, i_u8, h_parent as u8, 0);
            if (h_parent & 1) == 1 {
                fors_out[auth_off..auth_off + N].copy_from_slice(&cur_buf[sib_idx]);
                let (pairs, _rem) = cur_buf[..stride].as_flattened().as_chunks::<32>();
                pub_bulk.compress_many_32_sequential_trunc16(pairs, base_ctr, &mut raw_buf[..np]);
            } else {
                fors_out[auth_off..auth_off + N].copy_from_slice(&raw_buf[sib_idx]);
                let (pairs, _rem) = raw_buf[..stride].as_flattened().as_chunks::<32>();
                pub_bulk.compress_many_32_sequential_trunc16(pairs, base_ctr, &mut cur_buf[..np]);
            }
            stride = np;
            h_parent += 1;
        }
        // After 5 levels (odd), the 128 h=5 nodes reside in `raw_buf[..128]`.
        top_a[i * 128..(i + 1) * 128].copy_from_slice(&raw_buf[..128]);
        i += 1;
    }

    // Phase 2: Fused cross-tree SIMD waves across all 11 trees for h = 6..=12
    // (704 -> 352 -> 176 -> 88 -> 44 -> 22 -> 11), ping-ponging `top_a` <-> `raw_buf`.
    let mut per_tree = 128usize;
    let top_b = &mut raw_buf[..FORS_K * 64];
    let mut h_parent = 6usize;
    while h_parent <= FORS_A {
        let np = per_tree / 2;
        let shift = h_parent - 1;
        let from_a = (h_parent & 1) == 0;
        let mut k = 0usize;
        let mut ti = 0usize;
        while ti < FORS_K {
            let target = usize::from(fors_idx[ti]);
            let sib_idx = (target >> shift) ^ 1;
            let auth_off = FORS_K * N + (shift * FORS_K + ti) * N;
            if from_a {
                fors_out[auth_off..auth_off + N].copy_from_slice(&top_a[ti * per_tree + sib_idx]);
            } else {
                fors_out[auth_off..auth_off + N].copy_from_slice(&top_b[ti * per_tree + sib_idx]);
            }
            let base_ctr = t_fors_node(j, ti as u8, h_parent as u8, 0);
            let mut u = 0usize;
            while u < np {
                top_ctrs[k] = base_ctr + (u as u64);
                k += 1;
                u += 1;
            }
            ti += 1;
        }
        let tot = FORS_K * np;
        let th = if tot >= 128 { &pub_bulk } else { &pub_oc };
        if from_a {
            let (pairs, _rem) = top_a[..FORS_K * per_tree].as_flattened().as_chunks::<32>();
            th.compress_many_at_trunc16(pairs, &top_ctrs[..tot], &mut top_b[..tot]);
        } else {
            let (pairs, _rem) = top_b[..FORS_K * per_tree].as_flattened().as_chunks::<32>();
            th.compress_many_at_trunc16(pairs, &top_ctrs[..tot], &mut top_a[..tot]);
        }
        per_tree = np;
        h_parent += 1;
    }
    // After 7 levels (h=6..=12, odd count, starting from top_a), roots reside in `top_b[..11]`.
    roots.copy_from_slice(&top_b[..FORS_K]);

    fold11_with::<Blake3ServilBackend>(sk.public_seed(), j, &roots)
}

#[inline]
fn merkle_push_fors<B: SignBackend>(
    p: &[u8; 32],
    j: u64,
    tree_idx: usize,
    target: usize,
    leaf: usize,
    node_in: [u8; N],
    slots: &mut [[u8; N]; FORS_A],
    root: &mut [u8; N],
    out: &mut [u8],
    out_off: usize,
) {
    let mut node = node_in;
    let mut u = leaf;
    let mut h = 0usize;
    let mut done = false;
    while h < FORS_A && !done {
        if u == ((target >> h) ^ 1) {
            let auth_off = out_off + FORS_K * N + (h * FORS_K + tree_idx) * N;
            write_node16(out, auth_off, &node);
        }
        if (u & 1) == 0 {
            slots[h] = node;
            done = true;
        } else {
            let pair = pack_pair16(&slots[h], &node);
            let parent_u = u >> 1;
            let parent_h = h + 1;
            let ctr = t_fors_node(j, tree_idx as u8, parent_h as u8, parent_u as u16);
            node = B::thash16_in32(p, &pair, ctr);
            u = parent_u;
            if parent_h == FORS_A {
                *root = node;
            }
            h = parent_h;
        }
    }
}

/// Zero-allocation `#![no_std]` binary FORS signer (`~400 B` stack) parameterized over `B: SignBackend`:
/// streams 4 leaves at a time (`2 x 32 B` folded Dual PRF calls) through a 12-slot stack accumulator,
/// writing the bit-exact level-major `2,288` B FORS section at `out[out_off..out_off + 2288]` and
/// returning `val_0 = Fold11(roots)`.
pub(crate) fn fors_sign_compact_with<B: SignBackend>(sk: &SecretKey, j: u64, fors_idx: &[u16; FORS_K], out: &mut [u8], out_off: usize) -> [u8; N] {
    let mut roots = [[0u8; N]; FORS_K];
    let p = sk.public_seed();

    let mut i = 0usize;
    while i < FORS_K {
        let i_u8 = i as u8;
        let target = fors_idx[i] as usize;
        let mut slots = [[0u8; N]; FORS_A];
        let mut tree_root = [0u8; N];
        let mut start = 0usize;
        while start < FORS_T {
            let raw4 = sk.fors_prf_4_with::<B>(j, i_u8, (start >> 1) as u16);
            let leaf4 = B::fors_leaves_4(p, &raw4, t_fors_leaf(j, i_u8, start as u16));
            let mut k = 0usize;
            while k < 4 {
                let leaf_idx = start + k;
                if leaf_idx == target {
                    write_node16(out, out_off + i * N, &raw4[k]);
                }
                merkle_push_fors::<B>(p, j, i, target, leaf_idx, leaf4[k], &mut slots, &mut tree_root, out, out_off);
                k += 1;
            }
            start += 4;
        }
        roots[i] = tree_root;
        i += 1;
    }

    fold11_with::<B>(p, j, &roots)
}
