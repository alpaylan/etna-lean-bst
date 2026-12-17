import EtnaLean.Prop
import EtnaLean.BST.Props
import EtnaLean.BST.SpecLib
import EtnaLean.BST.Variants.Sb_delete_5
-- BST/Spec.lean over Sb_delete_5 (marauders variant `delete_5` active), in namespace BST.SpecSb_delete_5; kept for the proofs.
set_option linter.unusedVariables false
/-!
# ETNA BST: the properties

The properties of `workloads/Coq/BST/Src/Spec.v`, ported line by line; its reference functions
(keys, isBST, toList, the list model) are in `SpecLib.lean`, shared by every variant. Source:
`workloads/Coq/BST/Src/Spec.v` (github.com/jwshii/etna): 18 properties
(validity, postcondition, model-based and metamorphic). One deviation: the metamorphic properties
compare trees by bindings, as the Haskell workload does (`tree_equiv`). QuickChick's `-=>` and `==?` are
`Etna.implies` and `Etna.eqb` (`EtnaLean/Prop.lean`); `Some(b)` on the right of `-=>` is `b`.
-/

namespace BST.SpecSb_delete_5
open BST Tree BST.SpecLib BST.Sb_delete_5 Etna

/-! ## Validity properties -/

def prop_InsertValid (t : Tree) (k v : Nat) : Option Bool :=
  isBST t -=> isBST (insert k v t)

def prop_DeleteValid (t : Tree) (k : Nat) : Option Bool :=
  isBST t -=> isBST (delete k t)

def prop_UnionValid (t1 t2 : Tree) : Option Bool :=
  (isBST t1 && isBST t2) -=> isBST (union t1 t2)

/-! ## Postcondition properties -/

def prop_InsertPost (t : Tree) (k k' v : Nat) : Option Bool :=
  isBST t -=> (find k' (insert k v t) ==? if k = k' then some v else find k' t)

def prop_DeletePost (t : Tree) (k k' : Nat) : Option Bool :=
  isBST t -=> (find k' (delete k t) ==? if k = k' then none else find k' t)

def prop_UnionPost (t t' : Tree) (k : Nat) : Option Bool :=
  isBST t -=>
    (let lhs := find k (union t t')
     match find k t with
     | some rhs => lhs ==? some rhs
     | none =>
       match find k t' with
       | some rhs => lhs ==? some rhs
       | none => lhs ==? none)

/-! ## Model-based properties -/

def prop_InsertModel (t : Tree) (k v : Nat) : Option Bool :=
  isBST t -=> (toList (insert k v t) ==? L_insert (k, v) (deleteKey k (toList t)))

def prop_DeleteModel (t : Tree) (k : Nat) : Option Bool :=
  isBST t -=> (toList (delete k t) ==? deleteKey k (toList t))

def prop_UnionModel (t t' : Tree) : Option Bool :=
  (isBST t && isBST t') -=>
    (toList (union t t') ==? L_sort (L_unionBy (fun x _ => x) (toList t) (toList t')))

/-! ## Metamorphic properties -/

local infixr:25 " =~= " => tree_equiv

def prop_InsertInsert (t : Tree) (k k' v v' : Nat) : Option Bool :=
  isBST t -=>
    (insert k v (insert k' v' t) =~= if k = k' then insert k v t else insert k' v' (insert k v t))

def prop_InsertDelete (t : Tree) (k k' v : Nat) : Option Bool :=
  isBST t -=>
    (insert k v (delete k' t) =~= if k = k' then insert k v t else delete k' (insert k v t))

def prop_InsertUnion (t t' : Tree) (k v : Nat) : Option Bool :=
  (isBST t && isBST t') -=> (insert k v (union t t') =~= union (insert k v t) t')

def prop_DeleteInsert (t : Tree) (k k' v' : Nat) : Option Bool :=
  isBST t -=>
    (delete k (insert k' v' t) =~= if k = k' then delete k t else insert k' v' (delete k t))

def prop_DeleteDelete (t : Tree) (k k' : Nat) : Option Bool :=
  isBST t -=> (delete k (delete k' t) =~= delete k' (delete k t))

def prop_DeleteUnion (t t' : Tree) (k : Nat) : Option Bool :=
  (isBST t && isBST t') -=> (delete k (union t t') =~= union (delete k t) (delete k t'))

def prop_UnionDeleteInsert (t t' : Tree) (k v : Nat) : Option Bool :=
  (isBST t && isBST t') -=> (union (delete k t) (insert k v t') =~= insert k v (union t t'))

def prop_UnionUnionIdem (t : Tree) : Option Bool :=
  isBST t -=> (union t t =~= t)

def prop_UnionUnionAssoc (t1 t2 t3 : Tree) : Option Bool :=
  (isBST t1 && isBST t2 && isBST t3) -=> (union (union t1 t2) t3 =~= union t1 (union t2 t3))

/-- The variant's properties, for the runner and the strategies. -/
def props : Props where
  InsertValid := prop_InsertValid
  DeleteValid := prop_DeleteValid
  UnionValid := prop_UnionValid
  InsertPost := prop_InsertPost
  DeletePost := prop_DeletePost
  UnionPost := prop_UnionPost
  InsertModel := prop_InsertModel
  DeleteModel := prop_DeleteModel
  UnionModel := prop_UnionModel
  InsertInsert := prop_InsertInsert
  InsertDelete := prop_InsertDelete
  InsertUnion := prop_InsertUnion
  DeleteInsert := prop_DeleteInsert
  DeleteDelete := prop_DeleteDelete
  DeleteUnion := prop_DeleteUnion
  UnionDeleteInsert := prop_UnionDeleteInsert
  UnionUnionIdem := prop_UnionUnionIdem
  UnionUnionAssoc := prop_UnionUnionAssoc

end BST.SpecSb_delete_5
