import TableLaw
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized
open Desktop Desktop.Farm

/-- Computational boundary in the value-adapter model (including keyed-engine
    representation, dispatch and digest equality). No BLINCS callback. -/
structure Services where
  base : Fast.Backend
  vec : VectorOps

/-- The 10 distinct operations of the external library: initialize, one short
    compression, whole hash, many, path, paths, consecutive pairs, counter
    range, strided chains and chains with per-lane counters. No bound on
    signature quality or correctness is an assumption. -/
structure Conforms (e : Services) (H : Short) (D : Long) : Prop where
  verifier : Fast.Law e.base H D
  hash : ∀ (k : Key) (z : S U8), e.base.digest k z = ok (buffer (n := 32#usize) (D (bytes k) (msg z).val))
  large : Zipped (Fast.raw e.base) H
  bulk : Bulk e.vec H

/-- Both vectors already lent to the computation have the capacity guaranteed
    by the source constructor. No relation amongst their contents or with the
    key, message, FORS or signature. -/
structure Memory where
  val : rust_farms.Pool
  ready : Ready val

def load (s : blincs_verify.WotsVerifyScratch) : rust_rapid.one_time.WotsVerifyScratch :=
  { endpoints := s.endpoints, w_a := s.w_a, w_b := s.w_b, w_ctr := s.w_ctr, mid16 := s.mid16, mid4 := s.mid4 }

def store (s : rust_rapid.one_time.WotsVerifyScratch) : blincs_verify.WotsVerifyScratch :=
  { endpoints := s.endpoints, w_a := s.w_a, w_b := s.w_b, w_ctr := s.w_ctr, mid16 := s.mid16, mid4 := s.mid4 }

theorem scratch1 (s : blincs_verify.WotsVerifyScratch) : store (load s) = s := rfl
theorem scratch2 (s : rust_host.one_time.WotsVerifyScratch) : rust_host.unpack (rust_host.pack s) = s := rfl

/-- Acyclic linkage. The lower-level context contains *failure* in the
    otherwise recursive WOTS slot; `lookup` is the extracted speculative code,
    linked to ALL 22,528 compiler-evaluated constant bytes checked in Lean. -/
@[instance_reducible] def host (b : Fast.Backend) : blincs_verify.Engine := { Fast.raw b with
  wots := fun s p l t u d w => do
    let (value,z) ← @rust_rapid.one_time.verify_wots_layer_with (Fast.raw b) Const.lookup
      (load s) ⟨p⟩ l t u d w
    ok (value,store z) }

@[instance_reducible] def signer (e : Services) (q : Memory) : rust_host.Workers :=
  wire (host e.base) e.vec (tiled (host e.base) e.vec) q.val

noncomputable def rust (e : Services) (q : Memory) (h64 : System.Platform.numBits = 64) :
    Review.Transfer.API rust_host.Signet := api (host e.base) (signer e q) h64

variable {H : Short} {D : Long} {e : Services}

theorem Conforms.lib (h : Conforms e H D) : Library (host e.base) H D where
  init := h.verifier.base.init
  block := h.verifier.base.block
  message := h.verifier.base.message
  short := h.verifier.base.short
  many := h.verifier.base.many
  ascend := h.verifier.base.ascend
  forest := h.verifier.base.forest
  all := h.hash

theorem Conforms.wots (h : Conforms e H D) : WotsLaw (host e.base) H D := by
  intro sc p l t u m w len ht hu
  obtain ⟨z,hz⟩ := Fast.desktopKernel (B := Fast.raw e.base) (lut := Const.lookup)
    h.verifier.base h.verifier.batch Const.exactTables (load sc) p l t u m w len ht hu
  refine ⟨store z,?_⟩
  change (do
    let (value,r) ← @rust_rapid.one_time.verify_wots_layer_with (Fast.raw e.base) Const.lookup
      (load sc) ⟨p⟩ (word l.val) (word t) (word u) m w
    ok (value,store r)) = _
  rw [hz,bind_tc_ok]

theorem Conforms.work (h : Conforms e H D) (q : Memory) : Steps (signer e q) (packed H D) :=
  completeStages (B := host e.base) (v := e.vec) (q := q.val) h.lib.toHashLaw h.bulk h.large q.ready

/-- The four refinement obligations at the actual std Signet API. The boot
    function, worker calls, table lookup and pre-release self-check have all
    been instantiated with the candidate translations above. -/
theorem refines (h : Conforms e H D) (q : Memory) (h64 : System.Platform.numBits = 64) :
    Review.Transfer.Refines (packed H D) (rust e q h64) (Represents (packed H D)) :=
  Desktop.refines (B := host e.base) (w := signer e q) h.lib h.wots (h.work q) h64

/-- Exact success OR error on arbitrary candidates, not only honest signatures. -/
theorem verify (h : Conforms e H D) (k : Public) (m : S U8) (s : Signature) :
    let valid := verifyBytes (packed H D) concreteDecVK concreteDecSig (bytes k).val (msg m) (bytes s).val
    (@Desktop.run (host e.base) k m s = ok (.Ok ()) ↔ valid) ∧
    (@Desktop.run (host e.base) k m s = ok (.Err ()) ↔ ¬valid) ∧
    (@Desktop.run (host e.base) k m s = ok (.Ok ()) ∨ @Desktop.run (host e.base) k m s = ok (.Err ())) :=
  Desktop.verify (B := host e.base) h.lib h.wots k m s

/-- An independent backend can be used in the standalone verifier. -/
theorem substitute {b : Fast.Backend} (h : Conforms e H D) (q : Memory) (standalone : Fast.Law b H D)
    (h64 : System.Platform.numBits = 64) :
    withRustVerifier (rust e q h64) (Fast.link b) h64 = rust e q h64 :=
  Desktop.pair (B := host e.base) (w := signer e q) h.lib h.wots (h.work q) standalone h64
end Source.Optimized
#print axioms Source.Optimized.Conforms.wots
#print axioms Source.Optimized.Conforms.work
#print axioms Source.Optimized.refines
#print axioms Source.Optimized.verify
#print axioms Source.Optimized.substitute
