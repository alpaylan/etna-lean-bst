import EtnaLean.BST.Variants.SpecSf
/-!
# A defect of ETNA's Coq BST workload: metamorphic properties compare trees by shape

`workloads/Coq/BST/Src/Spec.v` states the metamorphic properties with `tree_eqb`, structural
equality of trees. The Haskell workload states them with `=~=`, equality of the in-order binding
lists. A correct BST operation fixes the bindings, not the shape, so under `tree_eqb` these
properties fail on the **correct** implementation. ETNA's Coq experiments use them as tasks
(`tool/benchtool/Tasks.py`: e.g. `insert_1` lists InsertInsert, InsertUnion, DeleteInsert and
UnionDeleteInsert), so a run can report a mutant found by a property the correct code also fails.

Below, `coq_<P>` is the property as Spec.v states it, over the correct code `Sf`. For each of the
seven properties a valid input on which it fails is checked by `decide`. At the same input the
port's property (bindings, as in Haskell) holds.
-/

namespace BST.Findings
open BST Tree BST.Sf BST.SpecLib BST.SpecSf Etna

def coq_InsertInsert (t : Tree) (k k' v v' : Nat) : Option Bool :=
  isBST t -=> tree_eqb (insert k v (insert k' v' t)) (if k = k' then insert k v t else insert k' v' (insert k v t))
def coq_InsertDelete (t : Tree) (k k' v : Nat) : Option Bool :=
  isBST t -=> tree_eqb (insert k v (delete k' t)) (if k = k' then insert k v t else delete k' (insert k v t))
def coq_InsertUnion (t t' : Tree) (k v : Nat) : Option Bool :=
  (isBST t && isBST t') -=> tree_eqb (insert k v (union t t')) (union (insert k v t) t')
def coq_DeleteInsert (t : Tree) (k k' v' : Nat) : Option Bool :=
  isBST t -=> tree_eqb (delete k (insert k' v' t)) (if k = k' then delete k t else insert k' v' (delete k t))
def coq_DeleteDelete (t : Tree) (k k' : Nat) : Option Bool :=
  isBST t -=> tree_eqb (delete k (delete k' t)) (delete k' (delete k t))
def coq_DeleteUnion (t t' : Tree) (k : Nat) : Option Bool :=
  (isBST t && isBST t') -=> tree_eqb (delete k (union t t')) (union (delete k t) (delete k t'))
def coq_UnionDeleteInsert (t t' : Tree) (k v : Nat) : Option Bool :=
  (isBST t && isBST t') -=> tree_eqb (union (delete k t) (insert k v t')) (insert k v (union t t'))

/-! Each witness is a valid input (the trees are BSTs); there the Coq form fails on the correct
code, and the port's form passes. Found by enumerating BSTs of at most 5 nodes. -/

theorem insertInsert_shape :
    coq_InsertInsert E 0 1 0 0 = some false ∧ prop_InsertInsert E 0 1 0 0 = some true := by decide
theorem insertDelete_shape :
    coq_InsertDelete (T E 1 0 (T E 2 0 E)) 0 1 0 = some false ∧
      prop_InsertDelete (T E 1 0 (T E 2 0 E)) 0 1 0 = some true := by decide
theorem insertUnion_shape :
    coq_InsertUnion E (T E 1 0 E) 0 0 = some false ∧ prop_InsertUnion E (T E 1 0 E) 0 0 = some true := by
  decide
theorem deleteInsert_shape :
    coq_DeleteInsert (T E 1 0 (T E 2 0 E)) 1 0 0 = some false ∧
      prop_DeleteInsert (T E 1 0 (T E 2 0 E)) 1 0 0 = some true := by decide
theorem deleteDelete_shape :
    coq_DeleteDelete (T E 1 0 (T (T E 2 0 (T E 3 0 E)) 4 0 (T E 5 0 E))) 2 4 = some false ∧
      prop_DeleteDelete (T E 1 0 (T (T E 2 0 (T E 3 0 E)) 4 0 (T E 5 0 E))) 2 4 = some true := by decide
theorem deleteUnion_shape :
    coq_DeleteUnion (T E 2 0 E) (T (T E 1 0 E) 3 0 E) 2 = some false ∧
      prop_DeleteUnion (T E 2 0 E) (T (T E 1 0 E) 3 0 E) 2 = some true := by decide
theorem unionDeleteInsert_shape :
    coq_UnionDeleteInsert (T E 1 0 E) (T E 2 0 E) 1 0 = some false ∧
      prop_UnionDeleteInsert (T E 1 0 E) (T E 2 0 E) 1 0 = some true := by decide

end BST.Findings
