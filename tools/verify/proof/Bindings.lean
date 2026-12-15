import Completion
open Aeneas Aeneas.Std Result
namespace Source.Link
open Optimized Desktop.Farm

/- Definition-level identities for the first-party cuts. No premise of a
   well-formed key, a successful call, or a correct algorithm. The independent
   inventory also matches each side to the Rust path and source coordinates.
   The TLS projections are in Loans and Returns (involve bind associativity). -/

theorem selector : blincs_verify.parse_selector = selector.parse_selector := rfl

theorem masks : rust_active.wots_mt_unrank_masks = blincs_masks.wots_mt_unrank_masks := rfl

theorem active : rust_wave.wots_mt_unrank_active = rust_active.wots_mt_unrank_active := rfl

theorem wave (b : Fast.Backend) :
    @blincs_verify.verify_wots_slice_with (Fast.link b) = (fun s p l t u m v => do
      let (x,d) ← @rust_wave.verify_wots_slice_with (Fast.raw b) (Fast.openScratch s) p l t u m v
      ok (x,Fast.closeScratch d)) := rfl

theorem root_selector (x : Key) : rust_host.coding.parse_selector x = (do
    let s ← blincs.coding.parse_selector x
    ok { fors_idx := s.fors_idx, j := s.j }) := rfl

theorem rapid (b : Fast.Backend) : @rust_host.one_time.verify_wots_layer_with (host b) =
    (fun sc eng l t u m v => do
      let (x,d) ← @rust_rapid.one_time.verify_wots_layer_with (Fast.raw b) Const.lookup (load (rust_host.pack sc))
        {hasher := eng.hasher} l t u m v
      ok (x,rust_host.unpack (store d))) := by
  funext sc eng l t u m v
  simp only [rust_host.one_time.verify_wots_layer_with]
  change (do
    let (x,d) ← (do
      let (r,s) ← @rust_rapid.one_time.verify_wots_layer_with (Fast.raw b) Const.lookup (load (rust_host.pack sc))
        {hasher := eng.hasher} l t u m v
      ok (r,store s))
    ok (x,rust_host.unpack d)) = _
  simp only [bind_tc_eq,Std.bind_assoc,bind_ok,Loans.unpair]

theorem build (e : Services) (q : Memory) : @rust_host.one_time.build_top_cache (signer e q) =
    (fun sk p => do
      let c ← @rust_farms.one_time.build_top_cache e.vec (Loans.tilesFor e) q.val (lowerKey sk) p
      ok {nodes := c.nodes}) := rfl

theorem forest (e : Services) (q : Memory) : @rust_host.few_time.fors_sign_host (signer e q) =
    fun sk pk => @rust_farms.few_time.fors_sign_host (host e.base) e.vec q.val (lowerKey sk) (publicKey pk) := rfl

theorem hypertree (e : Services) (q : Memory) : @rust_host.one_time.sign_hypertree_host (signer e q) =
    fun sk pk c x => @rust_farms.one_time.sign_hypertree_host (host e.base) e.vec (Loans.tilesFor e) q.val
      (lowerKey sk) (publicKey pk) (fromHeap c) (fields x) := rfl

theorem cache_eq : rust_cache.params.ct_eq_16 = rust_host.params.ct_eq_16 := rfl

theorem cache_addr : rust_cache.params.t_ht_node = rust_host.params.t_ht_node := rfl

theorem auth (B : blincs_verify.Engine) : @rust_farms.one_time.TopCache.auth_verified B =
    fun c h => @rust_cache.one_time.TopCache.auth_verified B { nodes := c.nodes } { hasher := h.hasher } := rfl

theorem digits (e : Services) : @rust_farms.coding.wots_mt_unrank (Loans.tilesFor e) =
    rust_digits.coding.wots_mt_unrank := rfl

theorem mask_data : rust_digits.coding.wots_mt_unrank_masks = rust_proofmasks.coding.wots_mt_unrank_masks := rfl

theorem lanes (e : Services) : @rust_farms.one_time.gen_wots_leaves_tile (Loans.tilesFor e) =
    (fun sc sk hb hc l t u n cap out => do
      let (z,o,y) ← @rust_lanes.one_time.gen_wots_leaves_tile (host e.base) e.vec (loadTile sc)
        { sk_seed := sk.sk_seed, sk_prf := sk.sk_prf } {hasher := hb.hasher} {hasher := hc.hasher} l t u n cap out
      ok (saveTile z,o,y)) := rfl

theorem lane_digits : rust_lanes.coding.wots_mt_unrank = rust_digits.coding.wots_mt_unrank := rfl

theorem lane_many (B : blincs_verify.Engine) (n : Usize) : @rust_lanes.engine.HashEngine.compress_many B n =
    fun h => @rust_farms.engine.HashEngine.compress_many B n {hasher := h.hasher} := rfl

theorem lane_strided (v : VectorOps) : @rust_lanes.engine.HashEngine.compress_chains_16_strided v =
    fun h => @rust_farms.engine.HashEngine.compress_chains_16_strided v {hasher := h.hasher} := rfl

theorem lane_range (v : VectorOps) : @rust_lanes.params.SecretKey.wots_prf_range v =
    fun sk => @rust_farms.params.SecretKey.wots_prf_range v {sk_seed := sk.sk_seed, sk_prf := sk.sk_prf} := rfl

theorem lane_chain : rust_lanes.params.t_wots_chain = rust_farms.params.t_wots_chain := rfl

theorem lane_quad : rust_lanes.params.t_wots_quad = blincs.params.t_wots_quad := rfl

theorem fast_digits : @rust_rapid.coding.wots_mt_unrank_active Const.lookup =
    @rust_bin.coding.wots_mt_unrank_active Const.data := rfl

theorem fast_many (B : blincs_verify.Engine) (n : Usize) : @rust_rapid.engine.HashEngine.compress_many B n =
    fun h => @rust_host.engine.HashEngine.compress_many B n {hasher := h.hasher} := rfl

theorem fast_one (B : blincs_verify.Engine) : @rust_rapid.engine.HashEngine.compress_at_n B =
    fun h => @rust_host.engine.HashEngine.compress_at_n B {hasher := h.hasher} := rfl

theorem fast_chain : rust_rapid.params.t_wots_chain = blincs.params.t_wots_chain := rfl

theorem fast_quad : rust_rapid.params.t_wots_quad = blincs.params.t_wots_quad := rfl

theorem issue (e : Services) (q : Memory) : @rust_issue.Signet.from_seed (host e.base) (signer e q) =
    (fun x => do
      let s ← @rust_host.Signet.from_seed (host e.base) (signer e q) x
      ok (rust_issue.wrap s)) := rfl

theorem root_client (e : Services) : @rust_intake.blincs.SignetId.verify (board e) =
    fun s => @rust_host.SignetId.verify (host e.base) {bytes := s.bytes} := rfl

theorem small_client (e : Services) : @rust_intake.blincs_verify.SignetId.verify (board e) =
    fun s => @blincs_verify.SignetId.verify (Fast.link e.base) {bytes := s.bytes} := rfl

end Source.Link
#print axioms Source.Link.selector
#print axioms Source.Link.masks
#print axioms Source.Link.active
#print axioms Source.Link.wave
#print axioms Source.Link.root_selector
#print axioms Source.Link.rapid
#print axioms Source.Link.build
#print axioms Source.Link.forest
#print axioms Source.Link.hypertree
#print axioms Source.Link.cache_eq
#print axioms Source.Link.cache_addr
#print axioms Source.Link.auth
#print axioms Source.Link.digits
#print axioms Source.Link.mask_data
#print axioms Source.Link.lanes
#print axioms Source.Link.lane_digits
#print axioms Source.Link.lane_many
#print axioms Source.Link.lane_strided
#print axioms Source.Link.lane_range
#print axioms Source.Link.lane_chain
#print axioms Source.Link.lane_quad
#print axioms Source.Link.fast_digits
#print axioms Source.Link.fast_many
#print axioms Source.Link.fast_one
#print axioms Source.Link.fast_chain
#print axioms Source.Link.fast_quad
#print axioms Source.Link.issue
#print axioms Source.Link.root_client
#print axioms Source.Link.small_client
