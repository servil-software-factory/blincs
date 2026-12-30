//! SME2-Contiguous Design X `WOTS-MT` (`w = 5, L = 64, S = 89`, `QuadFold64`) & profile-generic
//! hypertree signer (`Default [10, 22]`, `Embedded [9, 13]`, and `Expert` `1 <= d <= 4, 8 <= H <= 46`)
//! with bounded `<= 512 KiB` volatile-RAM `TopCache`.

#[cfg(feature = "std")]
use crate::params::{
    InvalidCache, MAX_LAYER_HEIGHT, VERIFYING_KEY_LEN, compress_at_16, compute_vk, ct_eq, fail_stop, heap_slot, host_top_cache_p_cut, t_ht_node, t_wots_fold,
};
use crate::params::{N, SecretKey, WOTS_LAYER_LEN, WOTS_LEN, WOTS_STEPS, quadfold64, t_wots_chain, wots_mt_unrank};
use blake3_servil_core::throughput::Compressor;
#[cfg(feature = "std")]
use core::fmt;

#[cfg(feature = "std")]
const HOST_WOTS_TILE_H: usize = 8;
#[cfg(feature = "std")]
const HOST_WOTS_TILE: usize = 1 << HOST_WOTS_TILE_H;

/// Internal tile scratch buffers (`624 KiB`) inside [`SigningWorkspace`], reused sequentially
/// across FORS signing (`fors_sign_host`), hypertree signing, and `TopCache` construction.
#[cfg(feature = "std")]
pub(crate) struct WotsTileScratch {
    pub(crate) raw: Box<[[u8; N]]>,
    pub(crate) cur: Box<[[u8; N]]>,
    pub(crate) mid0: Box<[[u8; N]]>,
    pub(crate) mid1: Box<[[u8; N]]>,
    pub(crate) ctrs: Box<[u64]>,
}

/// Caller-owned host signing scratch workspace (`630 KiB`) for [`crate::SigningKey::sign`] and
/// [`crate::SigningKey::sign_with`] across every supported shape (`Default`, `Embedded`, `Expert`).
///
/// Allocate once per signing thread and reuse across signatures for zero per-signature scratch
/// allocations; dropping the workspace immediately reclaims all `630 KiB`.
#[cfg(feature = "std")]
pub struct SigningWorkspace {
    pub(crate) tile: WotsTileScratch,
    tree_cur: Box<[[u8; N]; HOST_WOTS_TILE]>,
    tree_next: Box<[[u8; N]; HOST_WOTS_TILE / 2]>,
}

#[cfg(feature = "std")]
impl fmt::Debug for SigningWorkspace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SigningWorkspace { .. }")
    }
}

#[cfg(feature = "std")]
impl Default for SigningWorkspace {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "std")]
impl SigningWorkspace {
    /// Allocate a fresh `630 KiB` host signing workspace.
    pub fn new() -> Self {
        Self {
            tile: WotsTileScratch {
                raw: vec![[0u8; N]; HOST_WOTS_TILE * WOTS_LEN].into_boxed_slice(),
                cur: vec![[0u8; N]; HOST_WOTS_TILE * WOTS_LEN].into_boxed_slice(),
                mid0: vec![[0u8; N]; HOST_WOTS_TILE * 16].into_boxed_slice(),
                mid1: vec![[0u8; N]; HOST_WOTS_TILE * 4].into_boxed_slice(),
                ctrs: vec![0u64; HOST_WOTS_TILE * 16].into_boxed_slice(),
            },
            tree_cur: vec![[0u8; N]; HOST_WOTS_TILE].into_boxed_slice().try_into().expect("fixed length"),
            tree_next: vec![[0u8; N]; HOST_WOTS_TILE / 2].into_boxed_slice().try_into().expect("fixed length"),
        }
    }
}

/// Host volatile-RAM binary-heap cache for the top hypertree layer (`h = p_cut..=h_top`,
/// bounded at `<= 512 KiB` RAM: `p_cut = 8` / `512 KiB` for Default `[10, 22]`,
/// `p_cut = 0` / `256 KiB` for Embedded `[9, 13]`).
#[cfg(feature = "std")]
#[derive(Clone)]
pub(crate) struct TopCache {
    h_top: usize,
    p_cut: usize,
    nodes: Box<[[u8; N]]>,
}

#[cfg(feature = "std")]
impl TopCache {
    #[inline]
    pub(crate) fn root(&self) -> [u8; N] {
        self.nodes[1]
    }

    #[inline]
    pub(crate) const fn p_cut(&self) -> usize {
        self.p_cut
    }

    #[inline]
    fn frontier_len(&self) -> usize {
        1usize << (self.h_top - self.p_cut)
    }

    #[inline]
    pub(crate) fn frontier(&self, sub_idx: usize) -> &[u8; N] {
        &self.nodes[self.frontier_len() + sub_idx]
    }

    #[cfg(test)]
    pub(crate) fn corrupt_frontier_for_test(&mut self, sub_idx: usize) {
        let idx = self.frontier_len() + sub_idx;
        self.nodes[idx][0] ^= 0x80;
    }

    /// Export the `16 * 2^(h_top - p_cut)` non-secret frontier roots at height `p_cut`
    /// (`256 KiB` for Default `[10, 22]`, `128 KiB` for host Embedded `[9, 13]`).
    pub(crate) fn export_frontier(&self) -> Box<[u8]> {
        let frontier = &self.nodes[self.frontier_len()..];
        let mut out = vec![0u8; frontier.len() * N].into_boxed_slice();
        for (dst, src) in out.chunks_exact_mut(N).zip(frontier.iter()) {
            dst.copy_from_slice(src);
        }
        out
    }

    /// Copy the `h_top - p_cut` upper authentication siblings starting from `start_idx` at `p_cut`
    /// into `upper_auth_out`.
    pub(crate) fn write_upper_auth_path(&self, start_idx: usize, upper_auth_out: &mut [u8]) {
        let cache_h = self.h_top - self.p_cut;
        assert_eq!(upper_auth_out.len(), cache_h * N);
        let mut idx = start_idx;
        for step in 0..cache_h {
            let h = self.p_cut + step;
            let sib = self.nodes[heap_slot(self.h_top, h, idx ^ 1)];
            upper_auth_out[step * N..(step + 1) * N].copy_from_slice(&sib);
            idx >>= 1;
        }
    }

    /// Rebuild a verified `TopCache` from serialized frontier roots at height `p_cut`, enforcing
    /// exact length and constant-time `H_VK` commitment equality.
    pub(crate) fn from_frontier_bytes(sk: &SecretKey, verifying_key: &[u8; VERIFYING_KEY_LEN], cache_bytes: &[u8]) -> Result<Self, InvalidCache> {
        let shape = sk.shape();
        let top_layer = (shape.layers() - 1) as u8;
        let h_top = shape.height(top_layer as usize) as usize;
        let p_cut = host_top_cache_p_cut(h_top);
        let n_frontier = 1usize << (h_top - p_cut);
        if cache_bytes.len() != n_frontier * N {
            return Err(InvalidCache);
        }
        let mut nodes = vec![[0u8; N]; 2 * n_frontier].into_boxed_slice();
        for (slot, chunk) in nodes[n_frontier..].iter_mut().zip(cache_bytes.chunks_exact(N)) {
            slot.copy_from_slice(chunk);
        }
        reduce_top_cache_upper(sk, top_layer, h_top, p_cut, &mut nodes);
        let derived_vk = compute_vk(sk.public_seed(), &nodes[1], shape.to_bytes());
        if !ct_eq(&derived_vk, verifying_key) {
            return Err(InvalidCache);
        }
        Ok(Self { h_top, p_cut, nodes })
    }
}

/// Advance all 64 WOTS-MT chains in `cur` from step `0` to `4` for `(layer, pos)`, capturing
/// each signature chain element at `cut = 4 - v[c]` into `sig_out`.
fn wots_advance_and_capture(pub_oc: &Compressor, layer: u8, pos: u64, digest: &[u8; N], cur: &mut [[u8; N]], sig_out: &mut [u8]) {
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
}

/// Compute a batch (`1 <= n_leaves <= HOST_WOTS_TILE`) of contiguous `WOTS-MT` public keys
/// starting at `(layer, pos_start)`, leveraging Design X's SME2-contiguous `WOTS_PRF` and
/// stride-4 `WOTS_CHAIN`, optionally capturing one `WOTS_SignCapture` leaf in the same pass.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn gen_wots_leaves_batch(
    sc: &mut WotsTileScratch,
    sk: &SecretKey,
    pub_bulk: &Compressor,
    pub_oc: &Compressor,
    layer: u8,
    pos_start: u64,
    capture: Option<(usize, &[u8; N], &mut [u8])>,
    leaves_out: &mut [[u8; N]],
) {
    let n_leaves = leaves_out.len();
    assert!(n_leaves > 0 && n_leaves <= HOST_WOTS_TILE);
    let n_chains = n_leaves * WOTS_LEN;
    sk.wots_prf_range(true, layer, pos_start, 0, &mut sc.raw[..n_chains]);

    if let Some((rel, digest, sig_out)) = capture {
        assert!(rel < n_leaves && sig_out.len() == WOTS_LAYER_LEN);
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
        if rel + 1 < n_leaves {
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
        pub_bulk.compress_chains_16_strided_trunc16(
            &sc.raw[..n_chains],
            t_wots_chain(layer, pos_start, 0, 0),
            4,
            u32::from(WOTS_STEPS),
            &mut sc.cur[..n_chains],
        );
    }

    // Batched QuadFold64 across all `n_leaves` leaves in the batch (`16 -> 4 -> 1`).
    let m0 = n_leaves * 16;
    for l in 0..n_leaves {
        let base = t_wots_fold(layer, pos_start + l as u64, 0);
        for q in 0..16 {
            sc.ctrs[l * 16 + q] = base | (q as u64);
        }
    }
    let (b0, r0) = sc.cur[..n_chains].as_flattened().as_chunks::<64>();
    debug_assert!(r0.is_empty() && b0.len() == m0);
    let th0 = if m0 >= 64 { pub_bulk } else { pub_oc };
    th0.compress_many_at_trunc16(b0, &sc.ctrs[..m0], &mut sc.mid0[..m0]);

    let m1 = n_leaves * 4;
    for l in 0..n_leaves {
        let base = t_wots_fold(layer, pos_start + l as u64, 16);
        for q in 0..4 {
            sc.ctrs[l * 4 + q] = base | (q as u64);
        }
    }
    let (b1, r1) = sc.mid0[..m0].as_flattened().as_chunks::<64>();
    debug_assert!(r1.is_empty() && b1.len() == m1);
    let th1 = if m1 >= 64 { pub_bulk } else { pub_oc };
    th1.compress_many_at_trunc16(b1, &sc.ctrs[..m1], &mut sc.mid1[..m1]);

    for l in 0..n_leaves {
        sc.ctrs[l] = t_wots_fold(layer, pos_start + l as u64, 20);
    }
    let (b2, r2) = sc.mid1[..m1].as_flattened().as_chunks::<64>();
    debug_assert!(r2.is_empty() && b2.len() == n_leaves);
    let th2 = if n_leaves >= 64 { pub_bulk } else { pub_oc };
    th2.compress_many_at_trunc16(b2, &sc.ctrs[..n_leaves], leaves_out);
}

/// Reduce `1 << tile_h` leaves (`tile_h <= 8`) in `tree_cur[..1 << tile_h]` up `tile_h` levels,
/// optionally capturing the authentication path for `local_target` into `auth_out`, and returning
/// the subtree root at height `tile_h`.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn reduce_tile_in_place(
    tree_cur: &mut [[u8; N]; HOST_WOTS_TILE],
    tree_next: &mut [[u8; N]; HOST_WOTS_TILE / 2],
    pub_bulk: &Compressor,
    pub_oc: &Compressor,
    layer: u8,
    tree: u64,
    full_hl: u8,
    tile_h: usize,
    tile_idx: u64,
    target_opt: Option<usize>,
    mut auth_out_opt: Option<&mut [u8]>,
) -> [u8; N] {
    debug_assert!(tile_h <= HOST_WOTS_TILE_H);
    let mut stride = 1usize << tile_h;
    let (mut src, mut dst): (&mut [[u8; N]], &mut [[u8; N]]) = (&mut tree_cur[..stride], &mut tree_next[..stride / 2]);
    for h in 1..=tile_h {
        if let (Some(target), Some(auth_out)) = (target_opt, auth_out_opt.as_deref_mut()) {
            let sib = (target >> (h - 1)) ^ 1;
            auth_out[(h - 1) * N..h * N].copy_from_slice(&src[sib]);
        }
        let np = stride / 2;
        let (pairs, rem) = src[..stride].as_flattened().as_chunks::<32>();
        debug_assert!(rem.is_empty() && pairs.len() == np);
        let th = if np >= 64 { pub_bulk } else { pub_oc };
        let u_base = tile_idx << (tile_h - h);
        th.compress_many_32_sequential_trunc16(pairs, t_ht_node(layer, tree, full_hl, h as u8, u_base), &mut dst[..np]);
        core::mem::swap(&mut src, &mut dst);
        stride = np;
    }
    src[0]
}

/// Reduce the `h = p_cut + 1 ..= h_top` upper binary heap from populated frontier roots at
/// `nodes[n_frontier .. 2 * n_frontier]` up to `nodes[1]`.
#[cfg(feature = "std")]
fn reduce_top_cache_upper(sk: &SecretKey, top_layer: u8, h_top: usize, p_cut: usize, nodes: &mut [[u8; N]]) {
    let pub_bulk = sk.pub_bulk();
    let pub_oc = sk.pub_on_core();
    for h in (p_cut + 1)..=h_top {
        let np = 1usize << (h_top - h);
        let child_start = 2 * np;
        let parent_start = np;
        let (parents, children) = nodes.split_at_mut(child_start);
        let (pairs, rem) = children[..2 * np].as_flattened().as_chunks::<32>();
        debug_assert!(rem.is_empty() && pairs.len() == np);
        let th = if np >= 64 { &pub_bulk } else { &pub_oc };
        th.compress_many_32_sequential_trunc16(pairs, t_ht_node(top_layer, 0, h_top as u8, h as u8, 0), &mut parents[parent_start..parent_start + np]);
    }
}

/// Populate a contiguous slice of `TopCache` frontier roots starting at subtree `start_sub`.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn compute_frontier_slice(
    sc: &mut SigningWorkspace,
    sk: &SecretKey,
    top_layer: u8,
    h_top: usize,
    p_cut: usize,
    start_sub: usize,
    dst_frontier: &mut [[u8; N]],
) {
    let pub_oc = sk.pub_on_core();
    let pub_th = sk.pub_bulk();
    if p_cut <= HOST_WOTS_TILE_H {
        let subs_per_tile = (HOST_WOTS_TILE >> p_cut).max(1);
        for (chunk_idx, chunk) in dst_frontier.chunks_mut(subs_per_tile).enumerate() {
            let cur_sub = start_sub + chunk_idx * subs_per_tile;
            let n_subs = chunk.len();
            let n_leaves = n_subs << p_cut;
            let pos_start = (cur_sub as u64) << p_cut;
            gen_wots_leaves_batch(&mut sc.tile, sk, &pub_th, &pub_oc, top_layer, pos_start, None, &mut sc.tree_cur[..n_leaves]);
            if p_cut == 0 {
                chunk.copy_from_slice(&sc.tree_cur[..n_leaves]);
            } else {
                let mut stride = n_leaves;
                let (mut src, mut dst): (&mut [[u8; N]], &mut [[u8; N]]) = (&mut sc.tree_cur[..n_leaves], &mut sc.tree_next[..n_leaves / 2]);
                for h in 1..=p_cut {
                    let np = stride / 2;
                    let (pairs, rem) = src[..stride].as_flattened().as_chunks::<32>();
                    debug_assert!(rem.is_empty() && pairs.len() == np);
                    let th = if np >= 64 { &pub_th } else { &pub_oc };
                    let u_base = (cur_sub as u64) << (p_cut - h);
                    th.compress_many_32_sequential_trunc16(pairs, t_ht_node(top_layer, 0, h_top as u8, h as u8, u_base), &mut dst[..np]);
                    core::mem::swap(&mut src, &mut dst);
                    stride = np;
                }
                debug_assert_eq!(stride, n_subs);
                chunk.copy_from_slice(&src[..n_subs]);
            }
        }
    } else {
        let tiles_per_sub = 1u64 << (p_cut - HOST_WOTS_TILE_H);
        let mut stack = [[0u8; N]; MAX_LAYER_HEIGHT as usize];
        let mut pair = [0u8; 32];
        for (rel_sub, dst_slot) in dst_frontier.iter_mut().enumerate() {
            let sub_idx = (start_sub + rel_sub) as u64;
            let mut root = [0u8; N];
            for t in 0..tiles_per_sub {
                let global_tile_idx = (sub_idx << (p_cut - HOST_WOTS_TILE_H)) + t;
                let pos_start = global_tile_idx << HOST_WOTS_TILE_H;
                gen_wots_leaves_batch(&mut sc.tile, sk, &pub_th, &pub_oc, top_layer, pos_start, None, &mut sc.tree_cur[..]);
                let mut node = reduce_tile_in_place(
                    &mut sc.tree_cur,
                    &mut sc.tree_next,
                    &pub_th,
                    &pub_oc,
                    top_layer,
                    0,
                    h_top as u8,
                    HOST_WOTS_TILE_H,
                    global_tile_idx,
                    None,
                    None,
                );
                let mut idx = t;
                for h in HOST_WOTS_TILE_H..p_cut {
                    if (idx & 1) == 0 {
                        stack[h] = node;
                        break;
                    }
                    pair[..N].copy_from_slice(&stack[h]);
                    pair[N..].copy_from_slice(&node);
                    let parent_local = idx >> 1;
                    let parent_h = h + 1;
                    let parent_global = (sub_idx << (p_cut - parent_h)) + parent_local;
                    node = compress_at_16(&pub_oc, &pair, t_ht_node(top_layer, 0, h_top as u8, parent_h as u8, parent_global));
                    idx = parent_local;
                    if parent_h == p_cut {
                        root = node;
                    }
                }
            }
            *dst_slot = root;
        }
    }
}

/// Build the volatile-RAM top-layer `TopCache` (`h = p_cut..=h_top`, bounded at `<= 512 KiB`)
/// for `sk.shape()`, parallelizing across available CPU cores via `std::thread::scope` for large
/// top trees (`h_top >= 12`).
#[cfg(feature = "std")]
pub(crate) fn build_top_cache(sk: &SecretKey) -> TopCache {
    let shape = sk.shape();
    let top_layer = (shape.layers() - 1) as u8;
    let h_top = shape.height(top_layer as usize) as usize;
    let p_cut = host_top_cache_p_cut(h_top);
    let n_frontier = 1usize << (h_top - p_cut);
    let mut nodes = vec![[0u8; N]; 2 * n_frontier].into_boxed_slice();
    let frontier = &mut nodes[n_frontier..];

    let n_leaves = 1u64 << h_top;
    let avail = std::thread::available_parallelism().map(usize::from).unwrap_or(1);
    let subs_unit = if p_cut <= HOST_WOTS_TILE_H { (HOST_WOTS_TILE >> p_cut).max(1) } else { 1 };
    let n_workers = if n_leaves >= 4_096 && n_frontier >= 4 * subs_unit { avail.min(n_frontier / subs_unit) } else { 1 };

    if n_workers <= 1 {
        let mut sc = SigningWorkspace::new();
        compute_frontier_slice(&mut sc, sk, top_layer, h_top, p_cut, 0, frontier);
    } else {
        // Dynamic work-stealing over tile-aligned frontier batches so heterogeneous P/E cores
        // (e.g., Apple Silicon or hybrid x86) finish together with zero slow-core straggler tail.
        let batch_subs = if p_cut <= HOST_WOTS_TILE_H {
            let units_per_batch = (n_frontier / (subs_unit * n_workers)).clamp(1, 16);
            units_per_batch * subs_unit
        } else {
            1
        };
        let work = std::sync::Mutex::new(frontier.chunks_mut(batch_subs).enumerate());
        std::thread::scope(|scope| {
            for _ in 0..n_workers {
                scope.spawn(|| {
                    let mut sc = SigningWorkspace::new();
                    loop {
                        let next = work.lock().expect("work queue poisoned").next();
                        let Some((batch_idx, chunk)) = next else {
                            break;
                        };
                        compute_frontier_slice(&mut sc, sk, top_layer, h_top, p_cut, batch_idx * batch_subs, chunk);
                    }
                });
            }
        });
    }

    reduce_top_cache_upper(sk, top_layer, h_top, p_cut, &mut nodes);
    TopCache { h_top, p_cut, nodes }
}

/// Sign any subtree of height `sub_h` (`1 <= sub_h <= full_hl <= 40`) rooted at
/// `(layer, tree, h = sub_h, u = sub_idx)` using caller-owned `SigningWorkspace` (`0` heap
/// allocations), writing `wots_out` (`1,024` B) and `auth_out` (`sub_h * 16` B), and returning
/// the subtree root.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn sign_subtree_host(
    sc: &mut SigningWorkspace,
    sk: &SecretKey,
    pub_bulk: &Compressor,
    pub_oc: &Compressor,
    layer: u8,
    tree: u64,
    full_hl: u8,
    sub_h: usize,
    sub_idx: u64,
    local_target: u64,
    digest: &[u8; N],
    wots_out: &mut [u8],
    auth_out: &mut [u8],
) -> [u8; N] {
    assert_eq!(wots_out.len(), WOTS_LAYER_LEN);
    assert_eq!(auth_out.len(), sub_h * N);
    debug_assert!(sub_h > 0 && sub_h <= full_hl as usize);

    if sub_h <= HOST_WOTS_TILE_H {
        let n_leaves = 1usize << sub_h;
        let pos_start = (tree << full_hl) + (sub_idx << sub_h);
        let rel = local_target as usize;
        gen_wots_leaves_batch(&mut sc.tile, sk, pub_bulk, pub_oc, layer, pos_start, Some((rel, digest, wots_out)), &mut sc.tree_cur[..n_leaves]);
        return reduce_tile_in_place(&mut sc.tree_cur, &mut sc.tree_next, pub_bulk, pub_oc, layer, tree, full_hl, sub_h, sub_idx, Some(rel), Some(auth_out));
    }

    let n_tiles = 1u64 << (sub_h - HOST_WOTS_TILE_H);
    let target_tile = local_target >> HOST_WOTS_TILE_H;
    let target_in_tile = (local_target & ((HOST_WOTS_TILE - 1) as u64)) as usize;
    let mut stack = [[0u8; N]; MAX_LAYER_HEIGHT as usize];
    let mut root = [0u8; N];
    let mut pair = [0u8; 32];

    for t in 0..n_tiles {
        let global_tile_idx = (sub_idx << (sub_h - HOST_WOTS_TILE_H)) + t;
        let pos_start = (tree << full_hl) + (global_tile_idx << HOST_WOTS_TILE_H);
        let is_target_tile = t == target_tile;
        let cap = if is_target_tile { Some((target_in_tile, digest, &mut *wots_out)) } else { None };
        gen_wots_leaves_batch(&mut sc.tile, sk, pub_bulk, pub_oc, layer, pos_start, cap, &mut sc.tree_cur[..]);
        let mut node = reduce_tile_in_place(
            &mut sc.tree_cur,
            &mut sc.tree_next,
            pub_bulk,
            pub_oc,
            layer,
            tree,
            full_hl,
            HOST_WOTS_TILE_H,
            global_tile_idx,
            is_target_tile.then_some(target_in_tile),
            is_target_tile.then_some(&mut auth_out[..HOST_WOTS_TILE_H * N]),
        );
        let mut idx = t;
        for h in HOST_WOTS_TILE_H..sub_h {
            let target_at_h = local_target >> h;
            if idx == (target_at_h ^ 1) {
                auth_out[h * N..(h + 1) * N].copy_from_slice(&node);
            }
            if (idx & 1) == 0 {
                stack[h] = node;
                break;
            }
            pair[..N].copy_from_slice(&stack[h]);
            pair[N..].copy_from_slice(&node);
            let parent_local = idx >> 1;
            let parent_h = h + 1;
            let parent_global = (sub_idx << (sub_h - parent_h)) + parent_local;
            node = compress_at_16(pub_oc, &pair, t_ht_node(layer, tree, full_hl, parent_h as u8, parent_global));
            idx = parent_local;
            if parent_h == sub_h {
                root = node;
            }
        }
    }
    root
}

/// Sign any Option 3 hypertree (`1 <= d <= 4, 8 <= H <= 46`) using `top_cache` for the top layer
/// (`d - 1`), writing all WOTS signatures and Merkle auth paths into `ht_out`.
#[cfg(feature = "std")]
pub(crate) fn sign_hypertree_host(sc: &mut SigningWorkspace, sk: &SecretKey, top_cache: &TopCache, j: u64, fors_root: [u8; N], ht_out: &mut [u8]) {
    let pub_bulk = sk.pub_bulk();
    let pub_oc = sk.pub_on_core();
    let shape = sk.shape();
    let d = shape.layers();
    let top_layer = d - 1;

    let mut cur_digest = fors_root;
    let mut rem = j;
    let mut off = 0usize;

    for l in 0..top_layer {
        let hl = shape.height(l) as usize;
        let leaf = rem & ((1u64 << hl) - 1);
        let tree = rem >> hl;
        rem = tree;
        let layer_len = WOTS_LAYER_LEN + hl * N;
        let (wots_out, auth_out) = ht_out[off..off + layer_len].split_at_mut(WOTS_LAYER_LEN);
        cur_digest = sign_subtree_host(sc, sk, &pub_bulk, &pub_oc, l as u8, tree, hl as u8, hl, 0, leaf, &cur_digest, wots_out, auth_out);
        off += layer_len;
    }

    let h_top = shape.height(top_layer) as usize;
    let leaf_top = rem;
    let top_len = WOTS_LAYER_LEN + h_top * N;
    let (wots_top, auth_top) = ht_out[off..off + top_len].split_at_mut(WOTS_LAYER_LEN);
    let p_cut = top_cache.p_cut();
    if p_cut == 0 {
        let mut cur = [[0u8; N]; WOTS_LEN];
        sk.wots_prf_range(false, top_layer as u8, leaf_top, 0, &mut cur);
        wots_advance_and_capture(&pub_oc, top_layer as u8, leaf_top, &cur_digest, &mut cur, wots_top);
        top_cache.write_upper_auth_path(leaf_top as usize, auth_top);
    } else {
        let sub_idx = leaf_top >> p_cut;
        let local_target = leaf_top & ((1u64 << p_cut) - 1);
        let (lower_auth, upper_auth) = auth_top.split_at_mut(p_cut * N);
        let sub_root =
            sign_subtree_host(sc, sk, &pub_bulk, &pub_oc, top_layer as u8, 0, h_top as u8, p_cut, sub_idx, local_target, &cur_digest, wots_top, lower_auth);
        if !ct_eq(&sub_root, top_cache.frontier(sub_idx as usize)) {
            fail_stop();
        }
        top_cache.write_upper_auth_path(sub_idx as usize, upper_auth);
    }
    off += top_len;
    debug_assert_eq!(off, ht_out.len());
}

/// Zero-alloc single-leaf `WOTS_PK` (`309` calls) for `#![no_std]` `CompactSigningKey`.
pub(crate) fn wots_pk_single(sk: &SecretKey, pub_oc: &Compressor, layer: u8, pos: u64) -> [u8; N] {
    let mut raw = [[0u8; N]; WOTS_LEN];
    let mut ends = [[0u8; N]; WOTS_LEN];
    sk.wots_prf_range(false, layer, pos, 0, &mut raw);
    pub_oc.compress_chains_16_strided_trunc16(&raw, t_wots_chain(layer, pos, 0, 0), 4, u32::from(WOTS_STEPS), &mut ends);
    quadfold64(pub_oc, layer, pos, &ends)
}

/// Zero-alloc single-leaf `WOTS_SignCapture` (`309` calls) for `#![no_std]` `CompactSigningKey`.
pub(crate) fn wots_sign_capture_single(sk: &SecretKey, pub_oc: &Compressor, layer: u8, pos: u64, digest: &[u8; N], sig_out: &mut [u8]) -> [u8; N] {
    assert_eq!(sig_out.len(), WOTS_LAYER_LEN);
    let mut cur = [[0u8; N]; WOTS_LEN];
    sk.wots_prf_range(false, layer, pos, 0, &mut cur);
    wots_advance_and_capture(pub_oc, layer, pos, digest, &mut cur, sig_out);
    quadfold64(pub_oc, layer, pos, &cur)
}
