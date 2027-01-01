//! SME2-Contiguous Design X `WOTS-MT` (`w = 5, L = 64, S = 89`, `QuadFold64`) & profile-generic
//! hypertree signer (`Default [10, 22]`, `Embedded [9, 13]`, and `Expert` `1 <= d <= 4, 8 <= H <= 46`)
//! with a unified volatile-RAM `TopCache` (`256 KiB` frontier / `512 KiB` RAM for Default `[10, 22]`,
//! `2 KiB` frontier / `4 KiB` RAM for Embedded `[9, 13]` — byte-identical to `CompactSigningKey`).

#[cfg(feature = "std")]
use crate::params::{
    Blake3ServilBackend, InvalidCache, MAX_LAYER_HEIGHT, SigningWorkspace, VERIFYING_KEY_LEN, VerifyBackend, WOTS_LAYER_LEN, cache_p_cut, compute_vk_with,
    fail_stop, t_ht_node, t_wots_fold,
};
use crate::params::{N, SecretKey, SignBackend, WOTS_LEN, WOTS_STEPS, quadfold64_with, t_wots_chain, wots_mt_unrank, write_node16};
#[cfg(feature = "std")]
use blake3_servil_core::throughput::Compressor;
#[cfg(feature = "std")]
use core::num::NonZeroUsize;

#[cfg(feature = "std")]
const HOST_WOTS_TILE_H: usize = 8;
#[cfg(feature = "std")]
const HOST_WOTS_TILE: usize = 1 << HOST_WOTS_TILE_H;

/// Host volatile-RAM binary-heap cache for the top hypertree layer (`h = p_cut..=h_top`,
/// bounded at `<= 512 KiB` RAM: `p_cut = 8` / `512 KiB` for Default `[10, 22]`,
/// `p_cut = 6` / `4 KiB` for Embedded `[9, 13]`).
#[cfg(feature = "std")]
#[derive(Clone)]
pub(crate) struct TopCache {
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
        self.nodes.len() / 2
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
    /// (`256 KiB` for Default `[10, 22]`, `2 KiB` for Embedded `[9, 13]`).
    pub(crate) fn export_frontier(&self) -> Box<[u8]> {
        self.nodes[self.frontier_len()..].as_flattened().to_vec().into_boxed_slice()
    }

    /// Copy the `h_top - p_cut` upper authentication siblings starting from `start_idx` at `p_cut`
    /// into `upper_auth_out`.
    pub(crate) fn write_upper_auth_path(&self, start_idx: usize, upper_auth_out: &mut [u8]) {
        let mut slot = self.frontier_len() + start_idx;
        let mut off = 0usize;
        while off + N <= upper_auth_out.len() {
            upper_auth_out[off..off + N].copy_from_slice(&self.nodes[slot ^ 1]);
            slot >>= 1;
            off += N;
        }
        debug_assert_eq!(slot, 1);
    }

    /// Rebuild a verified `TopCache` from serialized frontier roots at height `p_cut`, enforcing
    /// exact length and constant-time `H_VK` commitment equality.
    pub(crate) fn from_frontier_bytes(sk: &SecretKey, verifying_key: &[u8; VERIFYING_KEY_LEN], cache_bytes: &[u8]) -> Result<Self, InvalidCache> {
        let shape = sk.shape();
        let top_layer = (shape.layers() - 1) as u8;
        let h_top = shape.height(top_layer as usize) as usize;
        let p_cut = cache_p_cut(h_top);
        let n_frontier = 1usize << (h_top - p_cut);
        if cache_bytes.len() != n_frontier * N {
            return Err(InvalidCache);
        }
        let mut nodes = vec![[0u8; N]; 2 * n_frontier].into_boxed_slice();
        nodes[n_frontier..].as_flattened_mut().copy_from_slice(cache_bytes);
        reduce_top_cache_upper(sk, top_layer, h_top, p_cut, &mut nodes);
        let derived_vk = compute_vk_with::<Blake3ServilBackend>(sk.public_seed(), &nodes[1], shape.to_bytes());
        if !Blake3ServilBackend::ct_eq_24(&derived_vk, verifying_key) {
            return Err(InvalidCache);
        }
        Ok(Self { p_cut, nodes })
    }
}

/// Shared per-layer signing/keygen parameters passed across host subtree helpers.
#[cfg(feature = "std")]
struct TreeCtx {
    pub_bulk: Compressor,
    pub_oc: Compressor,
    layer: u8,
    tree: u64,
    full_hl: u8,
}

#[cfg(feature = "std")]
impl TreeCtx {
    #[inline]
    fn new(sk: &SecretKey, layer: u8, tree: u64, full_hl: u8) -> Self {
        Self { pub_bulk: sk.pub_bulk(), pub_oc: sk.pub_on_core(), layer, tree, full_hl }
    }
}

/// Advance all 64 WOTS-MT chains in `cur` from step `0` to `4` for `(layer, pos)`, capturing
/// each signature chain element at `cut = 4 - v[c]` into `sig_out`.
#[cfg(feature = "std")]
fn wots_advance_and_capture(pub_oc: &Compressor, layer: u8, pos: u64, digest: &[u8; N], cur: &mut [[u8; N]], sig_out: &mut [u8]) {
    debug_assert_eq!(cur.len(), WOTS_LEN);
    debug_assert_eq!(sig_out.len(), WOTS_LAYER_LEN);
    let v = wots_mt_unrank(digest);
    let mut c0 = 0usize;
    while c0 < WOTS_LEN {
        if v[c0] == 4 {
            sig_out[c0 * N..(c0 + 1) * N].copy_from_slice(&cur[c0]);
        }
        c0 += 1;
    }
    let mut step_tmp = [[0u8; N]; WOTS_LEN];
    let mut step = 0u8;
    while step < WOTS_STEPS {
        pub_oc.compress_chains_16_strided_trunc16(cur, t_wots_chain(layer, pos, 0, step), 4, 1, &mut step_tmp);
        cur.copy_from_slice(&step_tmp);
        let done_steps = step + 1;
        let mut c = 0usize;
        while c < WOTS_LEN {
            if 4 - v[c] == done_steps {
                sig_out[c * N..(c + 1) * N].copy_from_slice(&cur[c]);
            }
            c += 1;
        }
        step += 1;
    }
}

/// Fill `count * per_leaf` WOTS fold counters (`fold_off..fold_off + per_leaf`) into `ctrs`.
#[cfg(feature = "std")]
#[inline]
fn fill_wots_fold_ctrs(ctrs: &mut [u64], layer: u8, pos_start: u64, count: usize, per_leaf: usize, fold_off: u8) {
    let mut l = 0usize;
    while l < count {
        let base = t_wots_fold(layer, pos_start + l as u64, fold_off);
        let mut q = 0usize;
        while q < per_leaf {
            ctrs[l * per_leaf + q] = base | (q as u64);
            q += 1;
        }
        l += 1;
    }
}

/// Compute `count` (`<= 256`) contiguous `WOTS-MT` public keys starting at `(ctx.layer, pos_start)`,
/// writing the resulting `count` leaves into `ws.nodes[..count]` (zero allocations), optionally
/// capturing one `WOTS_SignCapture` leaf at `rel` when `capture == true`.
#[cfg(feature = "std")]
fn gen_wots_leaves_tile(
    ws: &mut SigningWorkspace,
    sk: &SecretKey,
    ctx: &TreeCtx,
    pos_start: u64,
    count: usize,
    capture: bool,
    rel: usize,
    digest: &[u8; N],
    sig_out: &mut [u8],
) {
    assert!(count <= HOST_WOTS_TILE);
    let n_chains = count * WOTS_LEN;
    let (buf_a, buf_b, ctrs) = ws.split_halves();
    sk.wots_prf_range(true, ctx.layer, pos_start, 0, &mut buf_a[..n_chains]);

    if capture {
        assert!(rel < count && sig_out.len() == WOTS_LAYER_LEN);
        if rel > 0 {
            let prefix = rel * WOTS_LEN;
            ctx.pub_bulk.compress_chains_16_strided_trunc16(
                &buf_a[..prefix],
                t_wots_chain(ctx.layer, pos_start, 0, 0),
                4,
                u32::from(WOTS_STEPS),
                &mut buf_b[..prefix],
            );
        }
        let target_base = rel * WOTS_LEN;
        let target_pos = pos_start + (rel as u64);
        buf_b[target_base..target_base + WOTS_LEN].copy_from_slice(&buf_a[target_base..target_base + WOTS_LEN]);
        wots_advance_and_capture(&ctx.pub_oc, ctx.layer, target_pos, digest, &mut buf_b[target_base..target_base + WOTS_LEN], sig_out);
        if rel + 1 < count {
            let suffix_start = (rel + 1) * WOTS_LEN;
            ctx.pub_bulk.compress_chains_16_strided_trunc16(
                &buf_a[suffix_start..n_chains],
                t_wots_chain(ctx.layer, pos_start + (rel + 1) as u64, 0, 0),
                4,
                u32::from(WOTS_STEPS),
                &mut buf_b[suffix_start..n_chains],
            );
        }
    } else {
        ctx.pub_bulk.compress_chains_16_strided_trunc16(
            &buf_a[..n_chains],
            t_wots_chain(ctx.layer, pos_start, 0, 0),
            4,
            u32::from(WOTS_STEPS),
            &mut buf_b[..n_chains],
        );
    }

    // Batched QuadFold64 across all `count` leaves in the tile (`64 -> 16 -> 4 -> 1`),
    // ping-ponging `buf_b -> buf_a -> buf_b -> buf_a[..count]`.
    // Stage 1: 64 -> 16 (`buf_b -> buf_a`)
    let tot1 = count * 16;
    fill_wots_fold_ctrs(ctrs, ctx.layer, pos_start, count, 16, 0);
    let (blocks1, _rem1) = buf_b[..tot1 * 4].as_flattened().as_chunks::<64>();
    if tot1 >= 64 {
        ctx.pub_bulk.compress_many_at_trunc16(blocks1, &ctrs[..tot1], &mut buf_a[..tot1]);
    } else {
        ctx.pub_oc.compress_many_at_trunc16(blocks1, &ctrs[..tot1], &mut buf_a[..tot1]);
    }

    // Stage 2: 16 -> 4 (`buf_a -> buf_b`)
    let tot2 = count * 4;
    fill_wots_fold_ctrs(ctrs, ctx.layer, pos_start, count, 4, 16);
    let (blocks2, _rem2) = buf_a[..tot2 * 4].as_flattened().as_chunks::<64>();
    if tot2 >= 64 {
        ctx.pub_bulk.compress_many_at_trunc16(blocks2, &ctrs[..tot2], &mut buf_b[..tot2]);
    } else {
        ctx.pub_oc.compress_many_at_trunc16(blocks2, &ctrs[..tot2], &mut buf_b[..tot2]);
    }

    // Stage 3: 4 -> 1 (`buf_b -> buf_a[..count]`)
    fill_wots_fold_ctrs(ctrs, ctx.layer, pos_start, count, 1, 20);
    let (blocks3, _rem3) = buf_b[..count * 4].as_flattened().as_chunks::<64>();
    if count >= 64 {
        ctx.pub_bulk.compress_many_at_trunc16(blocks3, &ctrs[..count], &mut buf_a[..count]);
    } else {
        ctx.pub_oc.compress_many_at_trunc16(blocks3, &ctrs[..count], &mut buf_a[..count]);
    }
}

/// Reduce one binary Merkle level from `src[..2*np]` into `dst[..np]`, optionally copying
/// `src[sib]` into `auth_out[auth_off..auth_off + N]`.
#[cfg(feature = "std")]
#[inline]
fn reduce_one_level(ctx: &TreeCtx, src: &[[u8; N]], dst: &mut [[u8; N]], base_ctr: u64, capture: bool, sib: usize, auth_off: usize, auth_out: &mut [u8]) {
    if capture {
        auth_out[auth_off..auth_off + N].copy_from_slice(&src[sib]);
    }
    let np = dst.len();
    let (pairs, _rem) = src.as_flattened().as_chunks::<32>();
    if np >= 64 {
        ctx.pub_bulk.compress_many_32_sequential_trunc16(pairs, base_ctr, dst);
    } else {
        ctx.pub_oc.compress_many_32_sequential_trunc16(pairs, base_ctr, dst);
    }
}

/// Reduce `n_roots << levels` leaves currently in `ws.nodes[..n_roots << levels]` up `levels`
/// binary Merkle levels (`levels <= 8`), optionally capturing the auth path for one target when
/// `n_roots == 1`, and writing the `n_roots` resulting roots into `roots_out`.
#[cfg(feature = "std")]
fn reduce_levels_in_place(
    ws: &mut SigningWorkspace,
    ctx: &TreeCtx,
    levels: usize,
    start_root_idx: u64,
    capture: bool,
    capture_target: usize,
    auth_out: &mut [u8],
    roots_out: &mut [[u8; N]],
) {
    debug_assert!(levels >= 1 && levels <= HOST_WOTS_TILE_H);
    let mut stride = roots_out.len() << levels;
    let mut h = 1usize;
    while h <= levels {
        let np = stride / 2;
        let u_base = start_root_idx << (levels - h);
        let base_ctr = t_ht_node(ctx.layer, ctx.tree, ctx.full_hl, h as u8, u_base);
        let sib = (capture_target >> (h - 1)) ^ 1;
        let auth_off = (h - 1) * N;
        if (h & 1) == 1 {
            let (buf_a, buf_b, _) = ws.split_halves();
            reduce_one_level(ctx, &buf_a[..stride], &mut buf_b[..np], base_ctr, capture, sib, auth_off, auth_out);
        } else {
            let (buf_a, buf_b, _) = ws.split_halves();
            reduce_one_level(ctx, &buf_b[..stride], &mut buf_a[..np], base_ctr, capture, sib, auth_off, auth_out);
        }
        stride = np;
        h += 1;
    }
    debug_assert_eq!(stride, roots_out.len());
    if (levels & 1) == 1 {
        let (_, buf_b, _) = ws.split_halves();
        roots_out.copy_from_slice(&buf_b[..stride]);
    } else {
        let (buf_a, _, _) = ws.split_halves();
        roots_out.copy_from_slice(&buf_a[..stride]);
    }
}

/// Evaluate any subtree of height `sub_h` (`1 <= sub_h <= ctx.full_hl <= 40`) rooted at
/// `(ctx.layer, ctx.tree, h = sub_h, u = sub_idx)`, returning the subtree root and optionally
/// capturing WOTS signature + authentication path when `capture == true`.
#[cfg(feature = "std")]
fn eval_subtree_host(
    ws: &mut SigningWorkspace,
    sk: &SecretKey,
    ctx: &TreeCtx,
    sub_h: usize,
    sub_idx: u64,
    capture: bool,
    local_target: u64,
    digest: &[u8; N],
    wots_out: &mut [u8],
    auth_out: &mut [u8],
) -> [u8; N] {
    debug_assert!(sub_h >= 1 && sub_h <= ctx.full_hl as usize);
    if sub_h <= HOST_WOTS_TILE_H {
        let n_leaves = 1usize << sub_h;
        let pos_start = (ctx.tree << ctx.full_hl) + (sub_idx << sub_h);
        let mut root = [[0u8; N]; 1];
        if capture {
            assert_eq!(wots_out.len(), WOTS_LAYER_LEN);
            assert_eq!(auth_out.len(), sub_h * N);
        }
        let rel = local_target as usize;
        gen_wots_leaves_tile(ws, sk, ctx, pos_start, n_leaves, capture, rel, digest, wots_out);
        reduce_levels_in_place(ws, ctx, sub_h, sub_idx, capture, rel, auth_out, &mut root);
        return root[0];
    }

    if capture {
        assert_eq!(wots_out.len(), WOTS_LAYER_LEN);
        assert_eq!(auth_out.len(), sub_h * N);
    }
    let n_tiles = 1u64 << (sub_h - HOST_WOTS_TILE_H);
    let mut stack = [[0u8; N]; MAX_LAYER_HEIGHT as usize];
    let mut root = [0u8; N];
    let mut pair = [0u8; 32];
    let target_tile = local_target >> HOST_WOTS_TILE_H;
    let target_in_tile = (local_target & ((HOST_WOTS_TILE - 1) as u64)) as usize;

    let mut t = 0u64;
    while t < n_tiles {
        let global_tile_idx = (sub_idx << (sub_h - HOST_WOTS_TILE_H)) + t;
        let pos_start = (ctx.tree << ctx.full_hl) + (global_tile_idx << HOST_WOTS_TILE_H);
        let mut tile_root = [[0u8; N]; 1];
        let is_target_tile = capture && t == target_tile;
        gen_wots_leaves_tile(ws, sk, ctx, pos_start, HOST_WOTS_TILE, is_target_tile, target_in_tile, digest, wots_out);
        if is_target_tile {
            reduce_levels_in_place(ws, ctx, HOST_WOTS_TILE_H, global_tile_idx, true, target_in_tile, &mut auth_out[..HOST_WOTS_TILE_H * N], &mut tile_root);
        } else {
            reduce_levels_in_place(ws, ctx, HOST_WOTS_TILE_H, global_tile_idx, false, 0, auth_out, &mut tile_root);
        }

        let mut node = tile_root[0];
        let mut idx = t;
        let mut h = HOST_WOTS_TILE_H;
        let mut carrying = true;
        while h < sub_h && carrying {
            if capture && idx == ((local_target >> h) ^ 1) {
                auth_out[h * N..(h + 1) * N].copy_from_slice(&node);
            }
            if (idx & 1) == 0 {
                stack[h] = node;
                carrying = false;
            } else {
                pair[..N].copy_from_slice(&stack[h]);
                pair[N..].copy_from_slice(&node);
                let parent_local = idx >> 1;
                let parent_h = h + 1;
                let parent_global = (sub_idx << (sub_h - parent_h)) + parent_local;
                node = Blake3ServilBackend::thash16_in32(sk.public_seed(), &pair, t_ht_node(ctx.layer, ctx.tree, ctx.full_hl, parent_h as u8, parent_global));
                idx = parent_local;
                if parent_h == sub_h {
                    root = node;
                }
            }
            h += 1;
        }
        t += 1;
    }
    root
}

/// Reduce the `h = p_cut + 1 ..= h_top` upper binary heap from populated frontier roots at
/// `nodes[n_frontier .. 2 * n_frontier]` up to `nodes[1]`.
#[cfg(feature = "std")]
fn reduce_top_cache_upper(sk: &SecretKey, top_layer: u8, h_top: usize, p_cut: usize, nodes: &mut [[u8; N]]) {
    let pub_bulk = sk.pub_bulk();
    let pub_oc = sk.pub_on_core();
    let mut h = p_cut + 1;
    while h <= h_top {
        let np = 1usize << (h_top - h);
        let child_start = 2 * np;
        let parent_start = np;
        let (parents, children) = nodes.split_at_mut(child_start);
        let (pairs, _rem) = children[..2 * np].as_flattened().as_chunks::<32>();
        let th = if np >= 64 { &pub_bulk } else { &pub_oc };
        th.compress_many_32_sequential_trunc16(pairs, t_ht_node(top_layer, 0, h_top as u8, h as u8, 0), &mut parents[parent_start..parent_start + np]);
        h += 1;
    }
}

/// Populate a contiguous slice of `TopCache` frontier roots starting at subtree `start_sub`.
#[cfg(feature = "std")]
fn compute_frontier_slice(ws: &mut SigningWorkspace, sk: &SecretKey, ctx: &TreeCtx, p_cut: usize, start_sub: usize, dst_frontier: &mut [[u8; N]]) {
    let zero_digest = [0u8; N];
    let mut empty_wots = [0u8; 0];
    let mut empty_auth = [0u8; 0];
    if p_cut < HOST_WOTS_TILE_H {
        let subs_per_tile = HOST_WOTS_TILE >> p_cut;
        let mut off = 0usize;
        while off < dst_frontier.len() {
            let rem = dst_frontier.len() - off;
            let chunk_len = if rem < subs_per_tile { rem } else { subs_per_tile };
            let cur_sub = (start_sub + off) as u64;
            let n_leaves = chunk_len << p_cut;
            gen_wots_leaves_tile(ws, sk, ctx, cur_sub << p_cut, n_leaves, false, 0, &zero_digest, &mut empty_wots);
            reduce_levels_in_place(ws, ctx, p_cut, cur_sub, false, 0, &mut empty_auth, &mut dst_frontier[off..off + chunk_len]);
            off += chunk_len;
        }
    } else {
        let mut rel_sub = 0usize;
        while rel_sub < dst_frontier.len() {
            dst_frontier[rel_sub] =
                eval_subtree_host(ws, sk, ctx, p_cut, (start_sub + rel_sub) as u64, false, 0, &zero_digest, &mut empty_wots, &mut empty_auth);
            rel_sub += 1;
        }
    }
}

/// Build the volatile-RAM top-layer `TopCache` (`h = p_cut..=h_top`, bounded at `<= 512 KiB`)
/// for `sk.shape()`, parallelizing across up to `workers` caller-authorized threads.
#[cfg(feature = "std")]
pub(crate) fn build_top_cache(sk: &SecretKey, workers: NonZeroUsize) -> TopCache {
    let shape = sk.shape();
    let top_layer = (shape.layers() - 1) as u8;
    let h_top = shape.height(top_layer as usize) as usize;
    let p_cut = cache_p_cut(h_top);
    let n_frontier = 1usize << (h_top - p_cut);
    let mut nodes = vec![[0u8; N]; 2 * n_frontier].into_boxed_slice();
    let frontier = &mut nodes[n_frontier..];

    let subs_unit = if p_cut < HOST_WOTS_TILE_H { HOST_WOTS_TILE >> p_cut } else { 1 };
    let n_workers = workers.get().min((n_frontier / subs_unit).max(1));

    if n_workers <= 1 {
        let mut ws = SigningWorkspace::new();
        let ctx = TreeCtx::new(sk, top_layer, 0, h_top as u8);
        compute_frontier_slice(&mut ws, sk, &ctx, p_cut, 0, frontier);
    } else {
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
                    let mut ws = SigningWorkspace::new();
                    let ctx = TreeCtx::new(sk, top_layer, 0, h_top as u8);
                    loop {
                        let next = work.lock().expect("work queue poisoned").next();
                        let Some((batch_idx, chunk)) = next else {
                            break;
                        };
                        compute_frontier_slice(&mut ws, sk, &ctx, p_cut, batch_idx * batch_subs, chunk);
                    }
                });
            }
        });
    }

    reduce_top_cache_upper(sk, top_layer, h_top, p_cut, &mut nodes);
    TopCache { p_cut, nodes }
}

/// Sign any Option 3 hypertree (`1 <= d <= 4, 8 <= H <= 46`) using caller-owned `ws` and
/// `top_cache` for the top layer (`d - 1`), writing all WOTS signatures and Merkle auth paths
/// into `ht_out`.
#[cfg(feature = "std")]
pub(crate) fn sign_hypertree_host(ws: &mut SigningWorkspace, sk: &SecretKey, top_cache: &TopCache, j: u64, fors_root: [u8; N], ht_out: &mut [u8]) {
    let shape = sk.shape();
    let d = shape.layers();
    let top_layer = d - 1;
    let mut cur_digest = fors_root;
    let mut rem = j;
    let mut off = 0usize;

    let mut l = 0usize;
    while l < top_layer {
        let hl = shape.height(l) as usize;
        let leaf = rem & ((1u64 << hl) - 1);
        let tree = rem >> hl;
        rem = tree;
        let layer_len = WOTS_LAYER_LEN + hl * N;
        let (wots_out, auth_out) = ht_out[off..off + layer_len].split_at_mut(WOTS_LAYER_LEN);
        let ctx = TreeCtx::new(sk, l as u8, tree, hl as u8);
        cur_digest = eval_subtree_host(ws, sk, &ctx, hl, 0, true, leaf, &cur_digest, wots_out, auth_out);
        off += layer_len;
        l += 1;
    }

    let h_top = shape.height(top_layer) as usize;
    let leaf_top = rem;
    let top_len = WOTS_LAYER_LEN + h_top * N;
    let (wots_top, auth_top) = ht_out[off..off + top_len].split_at_mut(WOTS_LAYER_LEN);
    let p_cut = top_cache.p_cut();
    let sub_idx = leaf_top >> p_cut;
    let local_target = leaf_top & ((1u64 << p_cut) - 1);
    let (lower_auth, upper_auth) = auth_top.split_at_mut(p_cut * N);
    let ctx = TreeCtx::new(sk, top_layer as u8, 0, h_top as u8);
    let sub_root = eval_subtree_host(ws, sk, &ctx, p_cut, sub_idx, true, local_target, &cur_digest, wots_top, lower_auth);
    if !Blake3ServilBackend::ct_eq_16(&sub_root, top_cache.frontier(sub_idx as usize)) {
        fail_stop!("BLINCS host top-cache frontier mismatch");
    }
    top_cache.write_upper_auth_path(sub_idx as usize, upper_auth);
    off += top_len;
    debug_assert_eq!(off, ht_out.len());
}

/// Zero-alloc single-leaf `WOTS_PK` (`309` calls) for `#![no_std]` `CompactSigningKey` over `B`.
pub(crate) fn wots_pk_single_with<B: SignBackend>(sk: &SecretKey, layer: u8, pos: u64) -> [u8; N] {
    let raw = sk.wots_prf_64_with::<B>(layer, pos);
    let ends = B::wots_chains_64_step4(sk.public_seed(), &raw, t_wots_chain(layer, pos, 0, 0));
    quadfold64_with::<B>(sk.public_seed(), layer, pos, &ends)
}

/// Zero-alloc single-leaf `WOTS_SignCapture` (`309` calls) for `#![no_std]` `CompactSigningKey` over `B`.
pub(crate) fn wots_sign_capture_with<B: SignBackend>(sk: &SecretKey, layer: u8, pos: u64, digest: &[u8; N], out: &mut [u8], out_off: usize) -> [u8; N] {
    let v = wots_mt_unrank(digest);
    let mut cur = sk.wots_prf_64_with::<B>(layer, pos);
    let mut c0 = 0usize;
    while c0 < WOTS_LEN {
        if v[c0] == 4 {
            write_node16(out, out_off + c0 * N, &cur[c0]);
        }
        c0 += 1;
    }
    let mut step = 0u8;
    while step < WOTS_STEPS {
        cur = B::wots_chains_64_step1(sk.public_seed(), &cur, t_wots_chain(layer, pos, 0, step));
        let done_steps = step + 1;
        let mut c = 0usize;
        while c < WOTS_LEN {
            if 4 - v[c] == done_steps {
                write_node16(out, out_off + c * N, &cur[c]);
            }
            c += 1;
        }
        step += 1;
    }
    quadfold64_with::<B>(sk.public_seed(), layer, pos, &cur)
}
