import EtnaLean.BST.Claims.union_8.Claims
/-!
# Axioms of the BST/union_8 claims

Every line must print a subset of `propext`, `Classical.choice`, `Quot.sound`. Check with
`lake lean EtnaLean/BST/Claims/union_8/Axioms.lean` (not part of the `EtnaLean` build).
-/

-- BS (PROVED)
#print axioms BST.Claims.union_8.bug_soundness
-- FC (RESTRICTED: Sf.size x.t1 < fuel)
#print axioms BST.Claims.union_8.fix_correctness
-- FS (REFUTED)
#print axioms BST.Claims.union_8.fix_soundness_refuted
-- FS quantified: exact footprint noSwap, and how it relates to b
#print axioms BST.Claims.union_8.footprint_sound
#print axioms BST.Claims.union_8.footprint_exact
#print axioms BST.Claims.union_8.noSwap_false_of_member
#print axioms BST.Claims.union_8.fsWitness_shape_only
#print axioms BST.Claims.union_8.missWitness_fails_P
#print axioms BST.Claims.union_8.fix_correctness_refuted_without_fuel
