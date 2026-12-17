import EtnaLean.BST.Claims.union_7.Claims
/-!
# Axioms of the union_7 claims

Each must be a subset of `propext`, `Classical.choice`, `Quot.sound`. Check with
`lake lean EtnaLean/BST/Claims/union_7/Axioms.lean` (not part of the `EtnaLean` build).
-/

-- BS (restricted) and its refutation without the fuel bound
#print axioms BST.Claims.union_7.bug_sound
#print axioms BST.Claims.union_7.bug_sound_refuted_without_fuel_bound
-- FC (restricted) and its refutation without the fuel bound
#print axioms BST.Claims.union_7.fix_correct
#print axioms BST.Claims.union_7.fix_correct_refuted_without_fuel_bound
-- FS (refuted)
#print axioms BST.Claims.union_7.fix_sound_refuted
-- FS quantified: exact footprint r = agree, b ⊆ ¬r, and ¬r ∖ b split into B ∖ b and F ∖ B
#print axioms BST.Claims.union_7.Sb_union_eq_Sf_union_iff_agree
#print axioms BST.Claims.union_7.footprint_sound
#print axioms BST.Claims.union_7.footprint_exact
#print axioms BST.Claims.union_7.agree_eq_false_of_member
#print axioms BST.Claims.union_7.incompleteness_witness
#print axioms BST.Claims.union_7.collateral_witness
#print axioms BST.Claims.union_7.P_iff_Pf_of_toList_eq
