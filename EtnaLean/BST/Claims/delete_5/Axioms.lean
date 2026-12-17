import EtnaLean.BST.Claims.delete_5.Claims
/-!
# Axioms of the delete_5 claims

Each must be a subset of `propext`, `Classical.choice`, `Quot.sound`. Check with
`lake lean EtnaLean/BST/Claims/delete_5/Axioms.lean` (not part of the `EtnaLean` build).
-/

#print axioms BST.Claims.delete_5.bug_sound
#print axioms BST.Claims.delete_5.fix_correct
#print axioms BST.Claims.delete_5.fix_sound
#print axioms BST.Claims.delete_5.fix_changes_on_member
