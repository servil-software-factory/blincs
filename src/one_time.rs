//! SME2-Contiguous Design X `WOTS-MT` (`w = 5, L = 64, S = 89`, `QuadFold64`) & general Volatile
//! hypertree signer (`d in 1..=4`, `h_l in 1..=40`, `8 <= H <= 46`, `has_e_hi = false`) with
//! volatile-RAM `TopCache` (`C1` root binding + `C3` authentication-path check).

use crate::params::{N, SecretKey, WOTS_LAYER_LEN, WOTS_LEN, WOTS_STEPS, quadfold64, t_wots_chain, wipe_nodes, wots_mt_unrank};
#[cfg(feature = "std")]
use crate::params::{Shape, VERIFYING_KEY_LEN, compute_vk, ct_eq, heap_slot, t_ht_node, t_wots_fold, walk_ht_path};
use blake3_servil_core::throughput::TreeHasher;
#[cfg(feature = "std")]
use std::cell::RefCell;

#[cfg(feature = "std")]
const HOST_WOTS_TILE: usize = 256;

#[cfg(feature = "std")]
struct WotsTileScratch {
    raw: Box<[[u8; N]]>,
    cur: Box<[[u8; N]]>,
    mid0: Box<[[u8; N]]>,
    mid1: Box<[[u8; N]]>,
    ctrs: Box<[u64]>,
}

#[cfg(feature = "std")]
thread_local! {
    static WOTS_SCRATCH: RefCell<Option<WotsTileScratch>> = const { RefCell::new(None) };
}

#[cfg(feature = "std")]
impl WotsTileScratch {
    fn new() -> Self {
        Self {
            raw: vec![[0u8; N]; HOST_WOTS_TILE * WOTS_LEN].into_boxed_slice(),
            cur: vec![[0u8; N]; HOST_WOTS_TILE * WOTS_LEN].into_boxed_slice(),
            mid0: vec![[0u8; N]; HOST_WOTS_TILE * 16].into_boxed_slice(),
            mid1: vec![[0u8; N]; HOST_WOTS_TILE * 4].into_boxed_slice(),
            ctrs: vec![0u64; HOST_WOTS_TILE * 16].into_boxed_slice(),
        }
    }

    #[inline]
    fn with<R>(f: impl FnOnce(&mut Self) -> R) -> R {
        WOTS_SCRATCH.with(|cell| {
            let mut slot = cell.borrow_mut();
            let s = slot.get_or_insert_with(Self::new);
            let res = f(s);
            // Best-effort wipe of secret WOTS chain preimages and intermediate chain nodes.
            wipe_nodes(&mut s.raw);
            wipe_nodes(&mut s.cur);
            res
        })
    }
}

/// Host volatile-RAM binary-heap cache for the top hypertree layer (`h = 0..=h_top`, 1-based slots
/// `1..2^(h_top+1)`; `512 KiB` for canonical Volatile `[10, 10, 14]`).
#[cfg(feature = "std")]
#[derive(Clone)]
pub(crate) struct TopCache {
    hl: usize,
    nodes: Vec<[u8; N]>,
}

#[cfg(feature = "std")]
impl TopCache {
    #[inline]
    pub(crate) fn root(&self) -> [u8; N] {
        self.nodes[1]
    }

    #[inline]
    pub(crate) fn node(&self, h: usize, u: usize) -> [u8; N] {
        self.nodes[heap_slot(self.hl, h, u)]
    }

    /// Extract all `h_top` authentication siblings for `leaf_idx` and enforce Cache Rules C1
    /// (`H_VK(P, cache[1], shape4) == expected_vk`) and C3 (extracted path hashes to `cache[1]`).
    pub(crate) fn auth_verified(
        &self,
        pub_oc: &TreeHasher,
        p: &[u8; 32],
        shape: Shape,
        layer: u8,
        leaf_idx: usize,
        expected_vk: &[u8; VERIFYING_KEY_LEN],
        auth_out: &mut [u8],
    ) {
        assert_eq!(auth_out.len(), self.hl * N);
        let root = self.nodes[1];
        assert!(ct_eq(&compute_vk(p, &root, shape.to_bytes()), expected_vk), "BLINCS top cache C1 root binding mismatch");
        let mut idx = leaf_idx;
        for h in 0..self.hl {
            let sib = self.node(h, idx ^ 1);
            auth_out[h * N..(h + 1) * N].copy_from_slice(&sib);
            idx >>= 1;
        }
        let leaf = self.node(0, leaf_idx);
        let recomputed = walk_ht_path(pub_oc, &leaf, auth_out, layer, 0, self.hl as u8, leaf_idx as u64);
        assert!(ct_eq(&recomputed, &root), "BLINCS top cache C3 path integrity mismatch");
    }
}

/// Advance all 64 WOTS-MT chains in `cur` from step `0` to `4` for `(layer, pos)`, capturing
/// each signature chain element at `cut = 4 - v[c]` into `sig_out`.
fn wots_advance_and_capture(pub_oc: &TreeHasher, layer: u8, pos: u64, digest: &[u8; N], cur: &mut [[u8; N]], sig_out: &mut [u8]) {
    debug_assert_eq!(cur.len(), WOTS_LEN);
    debug_assert_eq!(sig_out.len(), WOTS_LAYER_LEN);
    let v = wots_mt_unrank(digest);
    for c in 0..WOTS_LEN {
        if v[c] == 4 {
            sig_out[c * N..(c + 1) * N].copy_from_slice(&cur[c]);
        }
    }
    let mut step_tmp = [[0u8; N]; WOTS_LEN];
    for step in 0..WOTS_STEPS {
        pub_oc.compress_chains_16_strided_trunc16(cur, t_wots_chain(layer, pos, 0, step), 4, 1, &mut step_tmp);
        cur.copy_from_slice(&step_tmp);
        let done_steps = step + 1;
        for c in 0..WOTS_LEN {
            if 4 - v[c] == done_steps {
                sig_out[c * N..(c + 1) * N].copy_from_slice(&cur[c]);
            }
        }
    }
    wipe_nodes(&mut step_tmp);
}

/// Compute `count` (`<= 256`) contiguous `WOTS-MT` public keys starting at `(layer, pos_start)`,
/// leveraging Design X's SME2-contiguous `WOTS_PRF` (`pos<<5|pair`) and stride-4 `WOTS_CHAIN`
/// (`pos<<8|(c<<2)|step`), optionally capturing one `WOTS_SignCapture` leaf in the same pass!
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn gen_wots_leaves_tile(
    sc: &mut WotsTileScratch,
    sk: &SecretKey,
    pub_bulk: &TreeHasher,
    pub_oc: &TreeHasher,
    layer: u8,
    pos_start: u64,
    count: usize,
    capture: Option<(usize, &[u8; N], &mut [u8])>,
    leaves_out: &mut [[u8; N]],
) {
    assert!(count <= HOST_WOTS_TILE && leaves_out.len() == count);
    let n_chains = count * WOTS_LEN;
    // Design X guarantees all 32*count WOTS_PRF pairs are strictly contiguous in counter space!
    sk.wots_prf_range(true, layer, pos_start, 0, &mut sc.raw[..n_chains]);

    if let Some((rel, digest, sig_out)) = capture {
        assert!(rel < count && sig_out.len() == WOTS_LAYER_LEN);
        if rel > 0 {
            let prefix = rel * WOTS_LEN;
            pub_bulk.compress_chains_16_strided_trunc16(
                &sc.raw[..prefix],
                t_wots_chain(layer, pos_start, 0, 0),
                4,
                u32::from(WOTS_STEPS),
                &mut sc.cur[..prefix],
            );
        }
        let target_base = rel * WOTS_LEN;
        let target_pos = pos_start + (rel as u64);
        sc.cur[target_base..target_base + WOTS_LEN].copy_from_slice(&sc.raw[target_base..target_base + WOTS_LEN]);
        wots_advance_and_capture(pub_oc, layer, target_pos, digest, &mut sc.cur[target_base..target_base + WOTS_LEN], sig_out);
        if rel + 1 < count {
            let suffix_start = (rel + 1) * WOTS_LEN;
            pub_bulk.compress_chains_16_strided_trunc16(
                &sc.raw[suffix_start..n_chains],
                t_wots_chain(layer, pos_start + (rel + 1) as u64, 0, 0),
                4,
                u32::from(WOTS_STEPS),
                &mut sc.cur[suffix_start..n_chains],
            );
        }
    } else {
        // Pure keygen/subtree wave: ALL 64*count chains in ONE stride-4 SIMD call!
        pub_bulk.compress_chains_16_strided_trunc16(
            &sc.raw[..n_chains],
            t_wots_chain(layer, pos_start, 0, 0),
            4,
            u32::from(WOTS_STEPS),
            &mut sc.cur[..n_chains],
        );
    }

    // Batched QuadFold64 across all `count` leaves in the tile (`16 -> 4 -> 1`).
    let m0 = count * 16;
    for l in 0..count {
        let base = t_wots_fold(layer, pos_start + l as u64, 0);
        for q in 0..16 {
            sc.ctrs[l * 16 + q] = base | (q as u64);
        }
    }
    let (b0, r0) = sc.cur[..n_chains].as_flattened().as_chunks::<64>();
    debug_assert!(r0.is_empty() && b0.len() == m0);
    pub_bulk.compress_many_at_trunc16(b0, &sc.ctrs[..m0], &mut sc.mid0[..m0]);

    let m1 = count * 4;
    for l in 0..count {
        let base = t_wots_fold(layer, pos_start + l as u64, 16);
        for q in 0..4 {
            sc.ctrs[l * 4 + q] = base | (q as u64);
        }
    }
    let (b1, r1) = sc.mid0[..m0].as_flattened().as_chunks::<64>();
    debug_assert!(r1.is_empty() && b1.len() == m1);
    pub_bulk.compress_many_at_trunc16(b1, &sc.ctrs[..m1], &mut sc.mid1[..m1]);

    for l in 0..count {
        sc.ctrs[l] = t_wots_fold(layer, pos_start + l as u64, 20);
    }
    let (b2, r2) = sc.mid1[..m1].as_flattened().as_chunks::<64>();
    debug_assert!(r2.is_empty() && b2.len() == count);
    let th2 = if count >= 64 { pub_bulk } else { pub_oc };
    th2.compress_many_at_trunc16(b2, &sc.ctrs[..count], leaves_out);
}

/// Build the full volatile-RAM top-layer `TopCache` (`h = 0..=h_top`) for `shape`.
#[cfg(feature = "std")]
pub(crate) fn build_top_cache(sk: &SecretKey) -> TopCache {
    let shape = sk.shape();
    let top_layer = (shape.layers() - 1) as u8;
    let hl = usize::from(shape.height(shape.layers() - 1));
    let n_leaves = 1usize << hl;
    let mut nodes = vec![[0u8; N]; 2 * n_leaves];
    let pub_bulk = sk.pub_bulk();
    let pub_oc = sk.pub_on_core();

    WotsTileScratch::with(|sc| {
        let mut leaf = 0usize;
        while leaf < n_leaves {
            let take = (n_leaves - leaf).min(HOST_WOTS_TILE);
            let dst = &mut nodes[n_leaves + leaf..n_leaves + leaf + take];
            gen_wots_leaves_tile(sc, sk, &pub_bulk, &pub_oc, top_layer, leaf as u64, take, None, dst);
            leaf += take;
        }
    });

    for h in 1..=hl {
        let np = 1usize << (hl - h);
        let child_start = 1usize << (hl - h + 1);
        let parent_start = 1usize << (hl - h);
        let (parents, children) = nodes.split_at_mut(child_start);
        let (pairs, rem) = children[..2 * np].as_flattened().as_chunks::<32>();
        debug_assert!(rem.is_empty() && pairs.len() == np);
        let th = if np >= 64 { &pub_bulk } else { &pub_oc };
        th.compress_many_32_sequential_trunc16(pairs, t_ht_node(top_layer, 0, hl as u8, h as u8, 0), &mut parents[parent_start..parent_start + np]);
    }

    TopCache { hl, nodes }
}

/// Sign one lower hypertree layer `layer < d - 1` (`tree`, `leaf`, `hl`): builds all `2^hl`
/// leaves (capturing WOTS signature at `leaf` in one pass), emits `wots_sig || auth_path` into
/// `layer_out`, and returns the subtree root.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn sign_lower_layer_host(
    sk: &SecretKey,
    pub_bulk: &TreeHasher,
    pub_oc: &TreeHasher,
    layer: u8,
    tree: u64,
    leaf: usize,
    hl: usize,
    digest: &[u8; N],
    layer_out: &mut [u8],
) -> [u8; N] {
    let n_leaves = 1usize << hl;
    assert_eq!(layer_out.len(), WOTS_LAYER_LEN + hl * N);
    let (wots_out, auth_out) = layer_out.split_at_mut(WOTS_LAYER_LEN);
    let pos_base = tree << hl;

    let mut cur = vec![[0u8; N]; n_leaves];
    WotsTileScratch::with(|sc| {
        let mut start = 0usize;
        while start < n_leaves {
            let take = (n_leaves - start).min(HOST_WOTS_TILE);
            let cap = if leaf >= start && leaf < start + take { Some((leaf - start, digest, &mut *wots_out)) } else { None };
            gen_wots_leaves_tile(sc, sk, pub_bulk, pub_oc, layer, pos_base + start as u64, take, cap, &mut cur[start..start + take]);
            start += take;
        }
    });

    let mut next = vec![[0u8; N]; n_leaves / 2];
    let mut stride = n_leaves;
    let mut idx = leaf;
    let (mut src, mut dst): (&mut [[u8; N]], &mut [[u8; N]]) = (&mut cur, &mut next);
    for h in 1..=hl {
        let sib = idx ^ 1;
        auth_out[(h - 1) * N..h * N].copy_from_slice(&src[sib]);
        let np = stride / 2;
        let (pairs, rem) = src[..stride].as_flattened().as_chunks::<32>();
        debug_assert!(rem.is_empty() && pairs.len() == np);
        let th = if np >= 64 { pub_bulk } else { pub_oc };
        th.compress_many_32_sequential_trunc16(pairs, t_ht_node(layer, tree, hl as u8, h as u8, 0), &mut dst[..np]);
        core::mem::swap(&mut src, &mut dst);
        stride = np;
        idx >>= 1;
    }
    src[0]
}

/// Sign the entire Volatile hypertree (`d` layers) using `top_cache` for layer `d - 1`,
/// writing all WOTS signatures and Merkle auth paths into `ht_out`.
#[cfg(feature = "std")]
pub(crate) fn sign_hypertree_host(sk: &SecretKey, vk: &[u8; VERIFYING_KEY_LEN], top_cache: &TopCache, j: u64, fors_root: [u8; N], ht_out: &mut [u8]) {
    let shape = sk.shape();
    let pub_bulk = sk.pub_bulk();
    let pub_oc = sk.pub_on_core();
    let mut cur = fors_root;
    let mut rem = j;
    let mut off = 0usize;
    let d = shape.layers();

    for l in 0..d {
        let hl = usize::from(shape.height(l));
        let leaf = (rem & ((1u64 << hl) - 1)) as usize;
        let tree = rem >> hl;
        rem = tree;
        let layer_len = WOTS_LAYER_LEN + hl * N;
        if l + 1 < d {
            cur = sign_lower_layer_host(sk, &pub_bulk, &pub_oc, l as u8, tree, leaf, hl, &cur, &mut ht_out[off..off + layer_len]);
        } else {
            debug_assert_eq!(tree, 0);
            let (wots_out, auth_out) = ht_out[off..off + layer_len].split_at_mut(WOTS_LAYER_LEN);
            wots_sign_only(sk, &pub_oc, l as u8, leaf as u64, &cur, wots_out);
            top_cache.auth_verified(&pub_oc, sk.public_seed(), shape, l as u8, leaf, vk, auth_out);
        }
        off += layer_len;
    }
    debug_assert_eq!(off, ht_out.len());
}

/// Single-leaf `WOTS_Sign` (`32` PRF + `167` active chain steps = `199` calls) for the cached top layer.
#[cfg(feature = "std")]
pub(crate) fn wots_sign_only(sk: &SecretKey, pub_oc: &TreeHasher, layer: u8, pos: u64, digest: &[u8; N], sig_out: &mut [u8]) {
    assert_eq!(sig_out.len(), WOTS_LAYER_LEN);
    let v = wots_mt_unrank(digest);
    let mut cur = [[0u8; N]; WOTS_LEN];
    sk.wots_prf_range(false, layer, pos, 0, &mut cur);
    for c in 0..WOTS_LEN {
        if v[c] == 4 {
            sig_out[c * N..(c + 1) * N].copy_from_slice(&cur[c]);
        }
    }
    // Advance only the active chains remaining at each step (cut = 4 - v[c]; 58 + 49 + 37 + 23 = 167 steps).
    let mut step_in = [[0u8; N]; WOTS_LEN];
    let mut step_ctr = [0u64; WOTS_LEN];
    let mut step_idx = [0usize; WOTS_LEN];
    let mut step_out = [[0u8; N]; WOTS_LEN];
    for step in 0..WOTS_STEPS {
        let mut cnt = 0usize;
        for c in 0..WOTS_LEN {
            if step < 4 - v[c] {
                step_in[cnt] = cur[c];
                step_ctr[cnt] = t_wots_chain(layer, pos, c as u8, step);
                step_idx[cnt] = c;
                cnt += 1;
            }
        }
        if cnt > 0 {
            pub_oc.compress_many_at_trunc16(&step_in[..cnt], &step_ctr[..cnt], &mut step_out[..cnt]);
            let done_steps = step + 1;
            for i in 0..cnt {
                let c = step_idx[i];
                cur[c] = step_out[i];
                if 4 - v[c] == done_steps {
                    sig_out[c * N..(c + 1) * N].copy_from_slice(&cur[c]);
                }
            }
        }
    }
    wipe_nodes(&mut cur);
    wipe_nodes(&mut step_in);
    wipe_nodes(&mut step_out);
}

/// Zero-alloc single-leaf `WOTS_PK` (`309` calls) for `#![no_std]` `CompactSigningKey`.
pub(crate) fn wots_pk_single(sk: &SecretKey, pub_oc: &TreeHasher, layer: u8, pos: u64) -> [u8; N] {
    let mut raw = [[0u8; N]; WOTS_LEN];
    let mut ends = [[0u8; N]; WOTS_LEN];
    sk.wots_prf_range(false, layer, pos, 0, &mut raw);
    pub_oc.compress_chains_16_strided_trunc16(&raw, t_wots_chain(layer, pos, 0, 0), 4, u32::from(WOTS_STEPS), &mut ends);
    wipe_nodes(&mut raw);
    quadfold64(pub_oc, layer, pos, &ends)
}

/// Zero-alloc single-leaf `WOTS_SignCapture` (`309` calls) for `#![no_std]` `CompactSigningKey`.
pub(crate) fn wots_sign_capture_single(sk: &SecretKey, pub_oc: &TreeHasher, layer: u8, pos: u64, digest: &[u8; N], sig_out: &mut [u8]) -> [u8; N] {
    assert_eq!(sig_out.len(), WOTS_LAYER_LEN);
    let mut cur = [[0u8; N]; WOTS_LEN];
    sk.wots_prf_range(false, layer, pos, 0, &mut cur);
    wots_advance_and_capture(pub_oc, layer, pos, digest, &mut cur, sig_out);
    let pk = quadfold64(pub_oc, layer, pos, &cur);
    wipe_nodes(&mut cur);
    pk
}
