//! Unified binary `FORS` (`F2(11 x 2^12)`: `k = 11` trees, height `a = 12`, `4,096` leaves/tree,
//! `45,056` leaves total, `2,288` B global level-major wire payload) + 4-call `Fold11` (`4+4+3->3->1`).

use crate::compact::MerkleStack;
use crate::engine::{Dispatch, HashEngine};
use crate::params::{FORS_A, FORS_K, FORS_SECTION_LEN, FORS_T, N, SecretKey, fold11, t_fors_leaf, t_fors_node, wipe_nodes};
#[cfg(feature = "std")]
use std::cell::RefCell;

#[cfg(feature = "std")]
struct ForsTreeScratch {
    raw: Box<[[u8; N]]>,
    cur: Box<[[u8; N]]>,
    next: Box<[[u8; N]]>,
    tree_cur: Box<[[u8; N]]>,
    top_a: Box<[[u8; N]]>,
    top_b: Box<[[u8; N]]>,
    top_ctrs: Box<[u64]>,
}

#[cfg(feature = "std")]
thread_local! {
    static FORS_SCRATCH: RefCell<Option<ForsTreeScratch>> = const { RefCell::new(None) };
}

#[cfg(feature = "std")]
impl ForsTreeScratch {
    fn new() -> Self {
        Self {
            raw: vec![[0u8; N]; FORS_T].into_boxed_slice(),
            cur: vec![[0u8; N]; FORS_T].into_boxed_slice(),
            next: vec![[0u8; N]; FORS_T / 2].into_boxed_slice(),
            tree_cur: vec![[0u8; N]; FORS_T / 4].into_boxed_slice(),
            top_a: vec![[0u8; N]; FORS_K * 128].into_boxed_slice(),
            top_b: vec![[0u8; N]; FORS_K * 64].into_boxed_slice(),
            top_ctrs: vec![0u64; FORS_K * 64].into_boxed_slice(),
        }
    }

    #[inline]
    fn with<R>(f: impl FnOnce(&mut Self) -> R) -> R {
        FORS_SCRATCH.with(|cell| {
            let mut slot = cell.borrow_mut();
            let s = slot.get_or_insert_with(Self::new);
            let res = f(s);
            // Best-effort wipe of secret FORS leaf preimages before releasing TLS scratch.
            wipe_nodes(&mut s.raw);
            res
        })
    }
}

/// Host binary FORS signing over all `45,056` leaves, writing the `2,288` B global level-major
/// FORS wire section (`11` leaf secrets followed by `12` levels x `11` XOR siblings) into
/// `fors_out` and returning `val_0 = Fold11(roots)`.
#[cfg(feature = "std")]
pub(crate) fn fors_sign_host(sk: &SecretKey, j: u64, fors_idx: &[u16; FORS_K], fors_out: &mut [u8]) -> [u8; N] {
    assert_eq!(fors_out.len(), FORS_SECTION_LEN);
    let pub_bulk = sk.pub_engine(Dispatch::Bulk);
    let pub_oc = sk.pub_engine(Dispatch::OnCore);
    let mut roots = [[0u8; N]; FORS_K];

    ForsTreeScratch::with(|sc| {
        // Phase 1: L2-hot per-tree PRF (2,048 pairs) + LEAF (4,096 leaves) + h=1..5 (4096->128).
        for i in 0..FORS_K {
            let i_u8 = i as u8;
            let target = usize::from(fors_idx[i]);
            sk.fors_prf_range(Dispatch::Bulk, j, i_u8, 0, &mut sc.raw);
            pub_bulk.compress_chains_16_strided(&sc.raw, t_fors_leaf(j, i_u8, 0), 1, 1, &mut sc.cur);

            // Emit leaf secret s_{J, i, x_i} at [16*i .. 16*(i+1)).
            fors_out[i * N..(i + 1) * N].copy_from_slice(&sc.raw[target]);

            // h = 1 sibling (from height-0 leaves): level-major slot (0 * 11 + i).
            let sib0 = target ^ 1;
            let off0 = FORS_K * N + i * N;
            fors_out[off0..off0 + N].copy_from_slice(&sc.cur[sib0]);

            let (pairs0, rem0) = sc.cur.as_flattened().as_chunks::<32>();
            debug_assert!(rem0.is_empty() && pairs0.len() == FORS_T / 2);
            pub_bulk.compress_many_32_seq(pairs0, t_fors_node(j, i_u8, 1, 0), &mut sc.next);

            // Levels h = 2..=5 (2048 -> 1024 -> 512 -> 256 -> 128).
            let mut stride = FORS_T / 2;
            let (mut src, mut dst) = (&mut *sc.next, &mut *sc.tree_cur);
            for h_parent in 2..=5usize {
                let np = stride / 2;
                let shift = h_parent - 1;
                let sib_idx = (target >> shift) ^ 1;
                let auth_off = FORS_K * N + (shift * FORS_K + i) * N;
                fors_out[auth_off..auth_off + N].copy_from_slice(&src[sib_idx]);
                let (pairs, rem) = src[..stride].as_flattened().as_chunks::<32>();
                debug_assert!(rem.is_empty() && pairs.len() == np);
                pub_bulk.compress_many_32_seq(pairs, t_fors_node(j, i_u8, h_parent as u8, 0), &mut dst[..np]);
                core::mem::swap(&mut src, &mut dst);
                stride = np;
            }
            debug_assert_eq!(stride, 128);
            sc.top_a[i * 128..(i + 1) * 128].copy_from_slice(&src[..128]);
        }

        // Phase 2: Fused cross-tree SIMD waves across all 11 trees for h = 6..=12
        // (704 -> 352 -> 176 -> 88 -> 44 -> 22 -> 11, every wave an exact multiple of 11!).
        let mut per_tree = 128usize;
        let (mut src, mut dst) = (&mut *sc.top_a, &mut *sc.top_b);
        for h_parent in 6..=FORS_A {
            let np = per_tree / 2;
            let shift = h_parent - 1;
            let mut k = 0usize;
            for i in 0..FORS_K {
                let target = usize::from(fors_idx[i]);
                let sib_idx = (target >> shift) ^ 1;
                let auth_off = FORS_K * N + (shift * FORS_K + i) * N;
                fors_out[auth_off..auth_off + N].copy_from_slice(&src[i * per_tree + sib_idx]);
                let base_ctr = t_fors_node(j, i as u8, h_parent as u8, 0);
                for u in 0..np {
                    sc.top_ctrs[k] = base_ctr + (u as u64);
                    k += 1;
                }
            }
            let tot = FORS_K * np;
            let (pairs, rem) = src[..FORS_K * per_tree].as_flattened().as_chunks::<32>();
            debug_assert!(rem.is_empty() && pairs.len() == tot);
            let eng = if tot >= 128 { &pub_bulk } else { &pub_oc };
            eng.compress_many(pairs, &sc.top_ctrs[..tot], &mut dst[..tot]);
            core::mem::swap(&mut src, &mut dst);
            per_tree = np;
        }
        debug_assert_eq!(per_tree, 1);
        roots.copy_from_slice(&src[..FORS_K]);
    });

    fold11(pub_oc.hasher(), j, &roots)
}

/// Zero-allocation `#![no_std]` binary FORS signer (`~400 B` stack): streams 4 leaves at a time
/// (`2 x 32 B` folded Dual PRF calls) through a 12-slot `MerkleStack<12>`, producing bit-exact
/// level-major `fors_out` (`2,288` B) and returning `val_0 = Fold11(roots)`.
pub(crate) fn fors_sign_compact(sk: &SecretKey, pub_eng: &HashEngine, j: u64, fors_idx: &[u16; FORS_K], fors_out: &mut [u8]) -> [u8; N] {
    assert_eq!(fors_out.len(), FORS_SECTION_LEN);
    let mut roots = [[0u8; N]; FORS_K];
    let mut raw4 = [[0u8; N]; 4];
    let mut leaf4 = [[0u8; N]; 4];

    for i in 0..FORS_K {
        let i_u8 = i as u8;
        let target = usize::from(fors_idx[i]);
        let mut stack = MerkleStack::<FORS_A>::new();

        for q in 0..(FORS_T / 4) {
            let base_leaf = q * 4;
            sk.fors_prf_range(Dispatch::OnCore, j, i_u8, (q * 2) as u16, &mut raw4);
            pub_eng.compress_chains_16_strided(&raw4, t_fors_leaf(j, i_u8, base_leaf as u16), 1, 1, &mut leaf4);
            for lane in 0..4 {
                let leaf = base_leaf + lane;
                if leaf == target {
                    fors_out[i * N..(i + 1) * N].copy_from_slice(&raw4[lane]);
                }
                stack.push(
                    pub_eng,
                    leaf,
                    leaf4[lane],
                    |h, u| t_fors_node(j, i_u8, h as u8, u as u16),
                    |h, u, node| {
                        if h < FORS_A && u == ((target >> h) ^ 1) {
                            let auth_off = FORS_K * N + (h * FORS_K + i) * N;
                            fors_out[auth_off..auth_off + N].copy_from_slice(node);
                        }
                    },
                );
            }
        }
        roots[i] = stack.root();
    }
    wipe_nodes(&mut raw4);

    fold11(pub_eng.hasher(), j, &roots)
}
