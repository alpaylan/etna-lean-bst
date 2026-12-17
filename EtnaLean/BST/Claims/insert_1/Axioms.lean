import EtnaLean.BST.Claims.insert_1.Claims
/-!
# Axioms of the BST/insert_1 claims

Each must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/BST/Claims/insert_1/Axioms.lean` (not part of the build).
-/

#print axioms BST.Claims.insert_1.bug_soundness
#print axioms BST.Claims.insert_1.fix_correctness
#print axioms BST.Claims.insert_1.fix_soundness
#print axioms BST.Claims.insert_1.fix_changes_output
