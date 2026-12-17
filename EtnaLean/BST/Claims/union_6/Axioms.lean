import EtnaLean.BST.Claims.union_6.Claims
/-!
# Axioms of the BST/union_6 claims

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/BST/Claims/union_6/Axioms.lean` (not part of the build).
-/

-- BS
#print axioms BST.Claims.union_6.bug_soundness
#print axioms BST.Claims.union_6.bug_soundness_refuted_without_fuel
-- FC
#print axioms BST.Claims.union_6.fix_correctness
#print axioms BST.Claims.union_6.fix_correctness_refuted_without_fuel
-- FS
#print axioms BST.Claims.union_6.fix_soundness_refuted
-- FS quantified: projection α = toList
#print axioms BST.Claims.union_6.fix_soundness_toList
#print axioms BST.Claims.union_6.PU_congr_toList
#print axioms BST.Claims.union_6.P_iff_PU
#print axioms BST.Claims.union_6.Pf_iff_PU
#print axioms BST.Claims.union_6.fix_soundness_P
-- FS quantified: exact footprint Agree
#print axioms BST.Claims.union_6.footprint_sound
#print axioms BST.Claims.union_6.footprint_exact
#print axioms BST.Claims.union_6.not_agree_of_member
#print axioms BST.Claims.union_6.not_agree_not_member
