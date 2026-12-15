import BringUp
open Aeneas Aeneas.Std Result
namespace Source.Adapter
open Optimized Hardware rust_office

/- Check every 0.20 method adapter against the same Rust item in the lower
   extraction. The engine carrier relation is `p ↔ engine p b`; this is a
   value relation, not an identification of physical data structures. -/
theorem create (p : Key) :
    blincs_verify.blake3_servil_core.throughput.TreeHasher.new (.Keyed p) = ok p ∧
    rust_host.blake3_servil_core.throughput.TreeHasher.new (.Keyed p) = ok p ∧
    rust_farms.blake3_servil_core.throughput.TreeHasher.new (.Keyed p) = ok p ∧
    throughput.TreeHasher.new (.Keyed p) = ok (engine p false) := ⟨rfl,rfl,rfl,constructor p⟩

theorem pinned (p : Key) (b : Bool) :
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core p = ok p ∧
    rust_host.blake3_servil_core.throughput.TreeHasher.on_this_core p = ok p ∧
    rust_farms.blake3_servil_core.throughput.TreeHasher.on_this_core p = ok p ∧
    throughput.TreeHasher.impl.on_this_core (engine p b) = ok (engine p true) := ⟨rfl,rfl,rfl,on_core p b⟩

theorem carrier (p : blake3_servil_core.throughput.TreeHasher) (b : Bool) :
    ∃ t : rust_office.throughput.TreeHasher, acquire p b = ok t ∧ key t.domain.key = p ∧
      t.domain.flags = 16#u8 ∧ t.on_this_core = b :=
  ⟨engine p b,acquired p b,key_cv p,rfl,rfl⟩

theorem repr_bytes : blake3_servil_core.Hash = rust_office.Hash ∧
    blake3_servil_core.ContextKey = rust_office.ContextKey := ⟨rfl,rfl⟩

theorem expose :
    blincs_verify.blake3_servil_core.Hash.as_bytes = rust_office.Hash.as_bytes ∧
    rust_host.blake3_servil_core.Hash.as_bytes = rust_office.Hash.as_bytes ∧
    rust_farms.blake3_servil_core.Hash.as_bytes = rust_office.Hash.as_bytes ∧
    rust_wave.blake3_servil_core.Hash.as_bytes = rust_office.Hash.as_bytes ∧
    blincs_verify.blake3_servil_core.Hash.from_bytes = rust_office.Hash.from_bytes ∧
    rust_host.blake3_servil_core.Hash.from_bytes = rust_office.Hash.from_bytes := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem equality :
    blincs_verify.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq =
      rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq ∧
    rust_host.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq =
      rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq :=
  ⟨Digest.replacement.symm,Digest.replacement.symm⟩

theorem startup (g : Gears) (b : Policy) :
    let e := linked g b
    @blincs_verify.blake3_servil_core.initialize (Fast.link e.base) = @rust_office.initialize g ∧
    @rust_host.blake3_servil_core.initialize (host e.base) = @rust_office.initialize g ∧
    @rust_intake.blake3_servil_core.initialize (board e) = @rust_office.initialize g ∧
    @rust_issue.blake3_servil_core.initialize (host e.base) = @rust_office.initialize g := ⟨rfl,rfl,rfl,rfl⟩

/-- The shared abstract digest slot is sound for both public names and both
    on-core choices. This requires the separate hot and cold lower laws. -/
theorem messages {g : Gears} (h : Lower g) (b : Policy) (p : Key) (x : S U8) (f : Bool) :
    let e := linked g b
    @blincs_verify.blake3_servil_core.convenience.hash_with (Fast.link e.base) (.Keyed p) x =
      @convenience.hash_with g (.Keyed p) x ∧
    @rust_host.blake3_servil_core.throughput.TreeHasher.hash (host e.base) p x =
      @throughput.TreeHasher.hash g (engine p f) x := by
  have exactD := (law h b).hash p x
  refine ⟨?_,?_⟩
  · rw [Hardware.cold,h.cold];exact exactD
  · rw [Hardware.hot]
    exact exactD.trans ((h.each (choice g f x.len)).hash p x).symm

variable (g : Gears) (b : Policy)

theorem single (p : Key) (x : S U8) (t : U64) :
    let e := (linked g b).base
    let result := @throughput.TreeHasher.compress_at g (engine p (b.one p x t)) x t
    @blincs_verify.blake3_servil_core.throughput.TreeHasher.compress_at (Fast.link e) p x t = result ∧
    @rust_host.blake3_servil_core.throughput.TreeHasher.compress_at (host e) p x t = result ∧
    @rust_farms.blake3_servil_core.throughput.TreeHasher.compress_at (host e) p x t = result ∧
    @rust_wave.blake3_servil_core.throughput.TreeHasher.compress_at (Fast.raw e) p x t = result := by
  rw [unpacking];exact ⟨rfl,rfl,rfl,rfl⟩

theorem many {n} (p : Key) (x : S (A U8 n)) (ts : S U64) (out : S Leaf) :
    let e := (linked g b).base
    let result := @throughput.TreeHasher.compress_many_at_trunc16 g n (engine p (b.many p x ts out)) x ts out
    @blincs_verify.blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 (Fast.link e) n p x ts out = result ∧
    @rust_host.blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 (host e) n p x ts out = result ∧
    @rust_farms.blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 (host e) n p x ts out = result ∧
    @rust_wave.blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 (Fast.raw e) n p x ts out = result := by
  rw [unpacking];exact ⟨rfl,rfl,rfl,rfl⟩

theorem path (p : Key) (v : Leaf) (x : S Leaf) (i : U32) (t d : U64) :
    let e := (linked g b).base
    let result := @throughput.TreeHasher.compress_merkle_path_trunc16 g (engine p (b.path p v x i t d)) v x i t d
    @blincs_verify.blake3_servil_core.throughput.TreeHasher.compress_merkle_path_trunc16 (Fast.link e) p v x i t d = result ∧
    @rust_host.blake3_servil_core.throughput.TreeHasher.compress_merkle_path_trunc16 (host e) p v x i t d = result ∧
    @rust_cache.blake3_servil_core.throughput.TreeHasher.compress_merkle_path_trunc16 (host e) p v x i t d = result := by
  rw [unpacking];exact ⟨rfl,rfl,rfl⟩

theorem paths (p : Key) (x : S Leaf) (n h : Usize) (i : S U32) (l : Option (S U64)) (t : S U64) (d : U64)
    (out : S Leaf) :
    let e := (linked g b).base
    let y := engine p (b.paths p x n h i l t d out)
    let result := @throughput.TreeHasher.compress_merkle_paths_trunc16 g y x n h i l t d out
    @blincs_verify.blake3_servil_core.throughput.TreeHasher.compress_merkle_paths_trunc16 (Fast.link e) p x n h i l t d out = result ∧
    @rust_host.blake3_servil_core.throughput.TreeHasher.compress_merkle_paths_trunc16 (host e) p x n h i l t d out = result := by
  rw [unpacking];exact ⟨rfl,rfl⟩

open rust_farms.blake3_servil_core.throughput in
theorem bulk :
    let v := (linked g b).vec
    @TreeHasher.compress_many_32_sequential_trunc16 v = (fun p x t out =>
      @throughput.TreeHasher.compress_many_32_sequential_trunc16 g (engine p (b.seq32 p x t out)) x t out) ∧
    @TreeHasher.compress_counter_range v = (fun p x t out =>
      @throughput.TreeHasher.compress_counter_range g (engine p (b.range p x t out)) x t out) ∧
    @TreeHasher.compress_chains_16_trunc16 v = (fun p x c s out =>
      @throughput.TreeHasher.compress_chains_16_trunc16 g (engine p (b.chains p x c s out)) x c s out) ∧
    @TreeHasher.compress_chains_16_strided_trunc16 v = (fun p x t d s out =>
      @throughput.TreeHasher.compress_chains_16_strided_trunc16 g (engine p (b.strided p x t d s out)) x t d s out) := by
  rw [unpacking];exact ⟨rfl,rfl,rfl,rfl⟩
end Source.Adapter
#print axioms Source.Adapter.create
#print axioms Source.Adapter.pinned
#print axioms Source.Adapter.carrier
#print axioms Source.Adapter.repr_bytes
#print axioms Source.Adapter.expose
#print axioms Source.Adapter.equality
#print axioms Source.Adapter.startup
#print axioms Source.Adapter.messages
#print axioms Source.Adapter.single
#print axioms Source.Adapter.many
#print axioms Source.Adapter.path
#print axioms Source.Adapter.paths
#print axioms Source.Adapter.bulk
