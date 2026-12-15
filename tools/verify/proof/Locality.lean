import SafeRelease

/-! Only the raw input slice reaches the whole-message slot. In particular
    neither the embedded worker composition nor the pre-release verifier
    consults a long-message hash for an internal record. -/
open Aeneas Aeneas.Std Result
namespace Source.Locality
open Optimized
abbrev Digest := Key → S U8 → Result Key

def replace (e : Services) (d : Digest) := {e with base := {e.base with digest := d}}

theorem host_backend (b : Fast.Backend) (d : Digest) :
    host {b with digest := d} = {host b with hash := d} := by rfl'

theorem small_backend (b : Fast.Backend) (d : Digest) :
    Fast.link {b with digest := d} = {Fast.link b with hash := d} := by rfl'

theorem workers (e : Services) (d : Digest) (q : Memory) :
    signer (replace e d) q = signer e q := by rfl'

variable (B : blincs_verify.Engine) (d : Digest)

theorem core : @rust_host.one_time.verify_core {B with hash := d} = @rust_host.one_time.verify_core B := by rfl'

theorem from_seed (w : rust_host.Workers) :
    @rust_host.Signet.from_seed {B with hash := d} w = @rust_host.Signet.from_seed B w := by rfl'

theorem verify_worker : @blincs_verify.verify_slice_from_x {B with hash := d} =
    @blincs_verify.verify_slice_from_x B := by rfl'

open rust_host in
theorem entire (p : Key) (m : S U8) :
    @content.hash_message_slice B p m = Std.bind B.init (fun _ => B.hash p m) := by
  simp only [content.hash_message_slice,params.ensure_init,blake3_servil_core.initialize,
    blake3_servil_core.throughput.TreeHasher.new,blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok,
    blake3_servil_core.throughput.TreeHasher.hash,blake3_servil_core.Hash.as_bytes,
    blincs_verify.blake3_servil_core.Hash.as_bytes,Std.bind_pure,ite_self]

open rust_host in
theorem imprint (w : Workers) (s : Signet) (draw : Result Key) (m : S U8)
    (same : ∀ p, d p m = B.hash p m) :
    @Signet.imprint {B with hash := d} w s draw m = @Signet.imprint B w s draw m := by
  simp only [Signet.imprint,Signet.imprint_with_opt_rand,content.derive_r_x_from_slice,
    Signet.sign_from_r_x,entire,core,same]
  rfl'

open rust_host in
theorem verify_bytes (id : SignetId) (m : S U8) (s : Signature) (same : ∀ p, d p m = B.hash p m) :
    @SignetId.verify_bytes {B with hash := d} id m s = @SignetId.verify_bytes B id m s := by
  simp only [SignetId.verify_bytes,entire,core,same]
  rfl'

/-- The standalone verifier bypasses the entire whole-message slot
    (including cold hash_with) on 0–64 bytes. -/
theorem standalone (id : blincs_verify.SignetId) (m : S U8) (s : Signature) (short : m.val.length ≤ 64) :
    @blincs_verify.SignetId.verify {B with hash := d} id m s = @blincs_verify.SignetId.verify B id m s := by
  have le : m.len ≤ 64#usize := (UScalar.le_equiv ..).mpr short
  simp only [blincs_verify.SignetId.verify,le,↓reduceIte,verify_worker]
  rfl'
end Source.Locality

namespace Source.Locality
open Optimized

variable (e : Services) (alt : Digest)

theorem setup (q : Memory) :
    @rust_host.Signet.from_seed (host (replace e alt).base) (signer (replace e alt) q) =
      @rust_host.Signet.from_seed (host e.base) (signer e q) := by
  rw [workers]
  exact (congrArg (fun b => @rust_host.Signet.from_seed b (signer e q)) (host_backend e.base alt)).trans
    (from_seed (host e.base) alt (signer e q))

theorem sign (q : Memory) (s : rust_host.Signet) (draw : Result Key) (m : S U8)
    (same : ∀ p, alt p m = e.base.digest p m) :
    @rust_host.Signet.imprint (host (replace e alt).base) (signer (replace e alt) q) s draw m =
      @rust_host.Signet.imprint (host e.base) (signer e q) s draw m := by
  rw [workers]
  have engine : host (replace e alt).base = {host e.base with hash := alt} := host_backend e.base alt
  rw [engine]; exact imprint _ _ _ _ _ _ same

theorem clients (m : S U8) (short : m.val.length ≤ 64) (same : ∀ p, alt p m = e.base.digest p m)
    (c : Loans.Client) (k s : S U8) : c.check (replace e alt) k m s = c.check e k m s := by
  have hostE : host (replace e alt).base = {host e.base with hash := alt} := host_backend e.base alt
  have smallE : Fast.link (replace e alt).base = {Fast.link e.base with hash := alt} := small_backend e.base alt
  cases c with
  | root =>
    have eq (id : rust_intake.blincs.SignetId) (y : Signature) :
        @rust_intake.blincs.SignetId.verify (board (replace e alt)) id m y =
          @rust_intake.blincs.SignetId.verify (board e) id m y := by
      change @rust_host.SignetId.verify_bytes (host (replace e alt).base) ⟨id.bytes⟩ m y =
        @rust_host.SignetId.verify_bytes (host e.base) ⟨id.bytes⟩ m y
      rw [hostE]; exact verify_bytes (host e.base) alt _ m y same
    simp only [Loans.Client.check,rust_intake.host,eq]
    rfl'
  | standalone =>
    have eq (id : rust_intake.blincs_verify.SignetId) (y : Signature) :
        @rust_intake.blincs_verify.SignetId.verify (board (replace e alt)) id m y =
          @rust_intake.blincs_verify.SignetId.verify (board e) id m y := by
      change @blincs_verify.SignetId.verify (Fast.link (replace e alt).base) ⟨id.bytes⟩ m y =
        @blincs_verify.SignetId.verify (Fast.link e.base) ⟨id.bytes⟩ m y
      rw [smallE]; exact standalone (Fast.link e.base) alt _ m y short
    simp only [Loans.Client.check,rust_intake.standalone,eq]
    rfl'
end Source.Locality
