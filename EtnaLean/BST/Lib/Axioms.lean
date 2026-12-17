import EtnaLean.BST.Lib.Sf
/-!
# Axioms of the correctness library for `Sf`

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/BST/Lib/Axioms.lean` (not part of the `EtnaLean` build).
-/

-- 1. The BST invariant and keys
#print axioms BST.SpecLib.isBST_T_iff
#print axioms BST.SpecLib.mem_keys_iff_mem_map_toList
-- 2. find on a BST
#print axioms BST.Sf.find_eq_L_find
#print axioms BST.SpecLib.sorted_toList
#print axioms BST.Sf.find_isSome_iff_mem_keys
-- 3. insert
#print axioms BST.Sf.isBST_insert
#print axioms BST.Sf.toList_insert
#print axioms BST.Sf.find_insert
-- 4. join / delete
#print axioms BST.Sf.isBST_join
#print axioms BST.Sf.toList_join
#print axioms BST.Sf.isBST_delete
#print axioms BST.Sf.toList_delete
#print axioms BST.Sf.find_delete
-- 5. below / above / union
#print axioms BST.Sf.find_below
#print axioms BST.Sf.find_above
#print axioms BST.SpecLib.eq_of_sorted_of_L_find_eq
#print axioms BST.Sf.isBST_union_
#print axioms BST.Sf.find_union_
#print axioms BST.Sf.toList_union_
#print axioms BST.Sf.isBST_union
#print axioms BST.Sf.find_union
#print axioms BST.Sf.toList_union
-- 6. The direct properties on valid inputs
#print axioms BST.SpecSf.prop_InsertPost_valid
#print axioms BST.SpecSf.prop_InsertModel_valid
#print axioms BST.SpecSf.prop_DeletePost_valid
#print axioms BST.SpecSf.prop_DeleteModel_valid
#print axioms BST.SpecSf.prop_UnionValid_valid
#print axioms BST.SpecSf.prop_UnionPost_valid
#print axioms BST.SpecSf.prop_UnionModel_valid
