import Blincs.Game
import Blincs.CommandProof

/-! Entry points for `check.py`. This module is checked but never linked.
The export collector follows the dependencies of these statements, including
hidden proofs and the definitions of the executable and its specification. -/

-- From the word operations to the two interfaces to keyed BLAKE3.
#print axioms Blincs.B3.compress_eq
#print axioms Blincs.B3.blockAt_eq
#print axioms Blincs.B3.output_seek
#print axioms Blincs.B3.short_eq
#print axioms Blincs.B3.keyed_eq
#print axioms Blincs.Proof.salt
#print axioms Blincs.Proof.challenge
#print axioms Blincs.Proof.starts

-- Tree construction, exact WOTS-MT digits and every component of the signature.
#print axioms Blincs.Tree.root_build
#print axioms Blincs.Tree.path_build
#print axioms Blincs.Digits.binom_eq
#print axioms Blincs.Digits.unrank_eq
#print axioms Blincs.Proof.digits
#print axioms Blincs.Proof.wotsPk
#print axioms Blincs.Proof.cuts
#print axioms Blincs.Proof.finish_cuts
#print axioms Blincs.Proof.forestPk
#print axioms Blincs.Proof.topRoot
#print axioms Blincs.Proof.topAuth
#print axioms Blincs.Proof.signCore
#print axioms Blincs.Proof.sign

-- Acceptance and rejection on arbitrary bytes, not just round trips.
#print axioms Blincs.Wire.same_iff
#print axioms Blincs.Proof.key_match
#print axioms Blincs.Proof.recoverForest
#print axioms Blincs.Proof.recoverWots
#print axioms Blincs.Proof.recoverLayer
#print axioms Blincs.Proof.recover
#print axioms Blincs.verify_exact

-- Legal calls succeed. Errors and malformed draws have specified outcomes.
#print axioms Blincs.Spec.honest
#print axioms Blincs.Proof.signer_public
#print axioms Blincs.Proof.signer_issue
#print axioms Blincs.keygen_exact
#print axioms Blincs.public_exact
#print axioms Blincs.sign_exact
#print axioms Blincs.run_exact
#print axioms Blincs.end_to_end
#print axioms Blincs.plan_exact
#print axioms Blincs.main_exact

-- Implementation in the published finite multi-user game.
#print axioms Blincs.Game.refines
#print axioms Blincs.Game.wins
#print axioms Blincs.Game.bound
#print axioms Blincs.Game.fresh_implies_win
#print axioms Blincs.Game.euf_bound
