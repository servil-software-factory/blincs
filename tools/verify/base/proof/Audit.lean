import Security

/-! Central axiom & statement audit for the BLINCS Rust-source refinement proof.
    Every listed theorem must depend ONLY on Lean's standard axioms
    `[propext, Classical.choice, Quot.sound]` (or a subset thereof). -/

-- 1. Standalone & host counter-tweak address encodings (all 12 host + 8 standalone)
#print axioms Source.Addresses.prfF
#print axioms Source.Addresses.leaf
#print axioms Source.Addresses.node
#print axioms Source.Addresses.foldF
#print axioms Source.Addresses.prfW
#print axioms Source.Addresses.chain
#print axioms Source.Addresses.foldW
#print axioms Source.Addresses.ht
#print axioms Source.Addresses.simple
#print axioms Source.Addresses.shared

-- 2. Selector decoding, hypertree coordinates, pair ordering, functional ct_eq_16, wire layout, FORS loop
#print axioms Source.Select.standalone
#print axioms Source.Select.host
#print axioms Source.Select.hMsg
#print axioms Source.Coord.challenge
#print axioms Source.Coord.room
#print axioms Source.Coord.standalone
#print axioms Source.Coord.host
#print axioms Source.ordered
#print axioms Source.ordered_host
#print axioms Source.equal16
#print axioms Source.Layout.view_dec
#print axioms Source.Layout.head
#print axioms Source.Layout.path
#print axioms Source.Layout.auth_eq
#print axioms Source.Layout.row_eq
#print axioms Source.Fors.all

-- 3. Unconditional WOTS-MT CNS bitmask & active-partition extraction proofs
#print axioms Source.Cns.refold
#print axioms Source.Cns.comb
#print axioms Source.Cns.c0
#print axioms Source.Cns.c1
#print axioms Source.Cns.c2
#print axioms Source.Cns.c3
#print axioms Source.Cns.inv64
#print axioms Source.Cns.inv32
#print axioms Source.Cns.masks
#print axioms Source.Active.active_eval
#print axioms Source.Active.active_valid
#print axioms Source.active_schedules

-- 4. Conditional extracted SignetId verifier equivalence (fixed-size & raw-byte length-checked)
#print axioms Source.result
#print axioms Source.verify
#print axioms Source.verifyRaw_iff
#print axioms Source.rustAccepts_iff

-- 5. Joint consistency / non-vacuity of HashLaw and WotsLaw
#print axioms Source.specEngine_hashLaw
#print axioms Source.specEngine_wotsLaw
#print axioms Source.contract_satisfiable

-- 6. Conditional security-bound transport to published capped MU-SUF-CMA theorem
#print axioms Source.refines_withRustVerifier
#print axioms Source.hybrid_refines
#print axioms Source.rust_verifier_bound
#print axioms Source.hybrid_security_bound
