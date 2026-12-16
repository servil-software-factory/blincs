import ProfileLoans
import ProfileSigning
import Headers

/-! Instrument only TLS writeback. In particular the `erase` equations
    below refer to the actual Rust release calls, not a dev trace or an
    ideal signer. Reuse the dev proof of scratch liveness by simulation. -/
open Aeneas Aeneas.Std Result rust_host
namespace Source.Profile.Carry
open Optimized Desktop.Farm
open Optimized.Loans (Thread pool retain erase before both unpair)

set_option maxRecDepth 21000
set_option maxHeartbeats 1600000

/-- All three service slots use release workers. There is no high-level
    signing assumption in `Services`. -/
@[instance_reducible] def workers (e : Services) (q : Thread) : Workers where
  make sk p := do
    let c ← @rust_farms.release.one_time.build_top_cache e.vec (Work.tiles e) (pool q) (lowerKey sk) p
    ok ⟨c.nodes⟩
  fors sk pk := @rust_farms.release.few_time.fors_sign_host (Fast.raw e.base) e.vec (pool q)
    (lowerKey sk) (publicKey pk)
  trees sk pk c x := @rust_farms.release.one_time.sign_hypertree_host (Fast.raw e.base) e.vec
    (Work.tiles e) (pool q) (lowerKey sk) (publicKey pk) (fromHeap c) (fields x)

def boot (e : Services) (q : Thread) (seed : Block64) : Result (Signet × Thread) := do
  @release.params.ensure_init (Rapid.install e.base)
  let (sk,p) ← @release.params.SecretKey.from_keypair_seed (Rapid.install e.base) seed
  let r ← Work.make e q (lowerKey sk) p
  retain { tile := r.2, wood := q.wood } do
    let top_cache : one_time.TopCache := { nodes := r.1.nodes }
    let root ← release.one_time.TopCache.root top_cache
    let pk ← @release.params.PublicKey.new (Rapid.install e.base) p root
    ok { seed, sk, pk, top_cache }

def generate (e : Services) (q : Thread) (seed : Block64) : Result (rust_issue.Signet × Thread) := do
  @rust_issue.release.params.ensure_init (Rapid.install e.base)
  let r ← boot e q seed
  ok (rust_issue.wrap r.1,r.2)

def step (e : Services) (q : Thread) (s : Signet) (r x : Key) (out : Signature) : Result (Signature × Thread) := do
  let sel ← release.coding.parse_selector x
  let coords ← release.params.HtCoords.from_j sel.j
  let i ← Std.lift (Usize.wrapping_add release.params.WIRE_SALT_OFF release.params.SALT_LEN)
  let (u,back) ← core.array.Array.index_mut
    (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) out
    { start := release.params.WIRE_SALT_OFF, «end» := i }
  let src ← Std.lift (Std.Array.to_slice r)
  let salt ← core.slice.Slice.copy_from_slice core.marker.CopyU8 u src
  let out1 := back salt
  both (Work.forest e q (lowerKey s.sk) (publicKey s.pk) coords.j sel.fors_idx out1)
    fun p => Work.trees e q (lowerKey s.sk) (publicKey s.pk) (fromHeap s.top_cache) (fields coords) p.1 p.2

def imprint (e : Services) (q : Thread) (s : Signet) (draw : Result Key) (m : S U8) :
    Result (Signature × Thread) := do
  let o ← randomness.Randomness.draw draw
  let (r,x) ← @release.content.derive_r_x_from_slice (Rapid.install e.base) s.sk s.pk o m
  let y ← step e q s r x (Std.Array.repeat 6656#usize 0#u8)
  retain y.2 do
    let pub_eng ← release.params.PublicKey.engine s.pk engine.Dispatch.OnCore
    let a ← release.params.PublicKey.impl.root s.pk
    let b ← @release.one_time.verify_core (Rapid.install e.base) pub_eng a x y.1
    massert b
    ok y.1

private theorem make (e : Services) (q : Thread) (sk : params.SecretKey) (p : Key) :
    @one_time.build_top_cache (workers e q) sk p =
      Std.bind (erase (Work.make e q (lowerKey sk) p)) (fun c => ok {nodes := c.nodes}) := by
  rw [Work.project_make]; rfl

theorem erase_boot (e : Services) (q : Thread) (x : Block64) :
    erase (boot e q x) = @release.Signet.from_seed (Rapid.install e.base) (workers e q) x := by
  simp only [boot,before,Loans.release,unpair,release.Signet.from_seed,make]
  simp only [erase,Std.bind_assoc,bind_ok]

theorem erase_generate (e : Services) (q : Thread) (x : Block64) :
    @rust_issue.release.Signet.generate (Rapid.install e.base) (workers e q) (ok (.Ok x)) =
      (do let s ← erase (generate e q x); ok (.Ok s)) := by
  simp only [rust_issue.release.Signet.generate,rust_issue.randomness.Randomness.draw_for_keygen_64,
    core.result.Result.Insts.CoreOpsTry.branch,rust_issue.release.Signet.from_seed,← erase_boot,
    generate,erase,Std.bind_assoc,bind_ok]

theorem erase_step (e : Services) (q : Thread) (s : Signet) (r x : Key) (z : Signature) :
    erase (step e q s r x z) = @release.Signet.sign_once (workers e q) s r x z := by
  simp only [step,before,Loans.project_both,Work.project_forest,Work.project_trees,unpair,release.Signet.sign_once]
  rfl

theorem erase_imprint (e : Services) (q : Thread) (s : Signet) (draw : Result Key) (m : S U8) :
    erase (imprint e q s draw m) = @release.Signet.imprint (Rapid.install e.base) (workers e q) s draw m := by
  simp only [imprint,before,Loans.release,unpair,release.Signet.imprint,release.Signet.imprint_with_opt_rand,
    release.Signet.sign_from_r_x]
  simp only [← erase_step,erase,Std.bind_assoc,bind_ok]

/-- Key loading and challenge generation do not consult the WOTS
    service. Compare through an empty slot, without evaluating WOTS. -/
@[instance_reducible] private def blank (b : blincs_verify.Engine) : blincs_verify.Engine :=
  { b with wots := fun _ _ _ _ _ _ _ => fail .panic }

private theorem loadBlank (b) :
    @params.SecretKey.from_keypair_seed b = @params.SecretKey.from_keypair_seed (blank b) := rfl

private theorem deriveBlank (b) :
    @content.derive_r_x_from_slice b = @content.derive_r_x_from_slice (blank b) := rfl

private theorem swapped (e : Services) : blank (host e.base) = blank (Rapid.install e.base) := by
  simp +instances only [blank,host,Rapid.install]

/-- These are relations on the complete returned pairs, not just on
    the public bytes after erasure. -/
theorem load (e : Services) (q : Thread) (seed : Block64) : Keeps (Loans.boot e q seed) (boot e q seed) := by
  have eq : @params.SecretKey.from_keypair_seed (host e.base) =
      @params.SecretKey.from_keypair_seed (Rapid.install e.base) := by
    rw [loadBlank,swapped,← loadBlank]
  simp only [Loans.boot,boot,retain,eq]
  follow_profile
  · exact Keeps.same _
  · exact @Signing.expand (Rapid.install e.base) _
  · exact Work.make_step ..
  · exact Keeps.same _
  · exact Keeps.same _

theorem keygen (e : Services) (q : Thread) (x : Block64) :
    Keeps (Loans.generate e q x) (generate e q x) := by
  unfold Loans.generate generate
  follow_profile
  · exact Keeps.same _
  · exact load ..

theorem sign (e : Services) (q : Thread) (s : Signet) (r x : Key) (buf : Signature) :
    Keeps (Loans.step e q s r x buf) (step e q s r x buf) := by
  simp only [Loans.step,step,both,global_simps]
  follow_profile
  · exact Host.selector _
  · exact Host.coords _
  · exact Work.forest_step ..
  · exact Work.trees_step ..

theorem issue {e : Services} (h : Matches e) (q : Thread) (s : Signet) (draw : Result Key) (m : S U8) :
    Keeps (Loans.imprint e q s draw m) (imprint e q s draw m) := by
  have eq : @content.derive_r_x_from_slice (host e.base) =
      @content.derive_r_x_from_slice (Rapid.install e.base) := by
    rw [deriveBlank,swapped,← deriveBlank]
  simp only [Loans.imprint,imprint,retain,eq,Signing.core h]
  follow_profile
  · exact @Signing.derive (Rapid.install e.base) ..
  · exact sign ..
  · exact Keeps.same _
  · exact Keeps.same _

end Source.Profile.Carry
#print axioms Source.Profile.Carry.erase_boot
#print axioms Source.Profile.Carry.erase_generate
#print axioms Source.Profile.Carry.erase_step
#print axioms Source.Profile.Carry.erase_imprint
#print axioms Source.Profile.Carry.keygen
#print axioms Source.Profile.Carry.issue
