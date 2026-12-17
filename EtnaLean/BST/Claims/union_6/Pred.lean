import EtnaLean.BST.Variants.Sb_union_6
import EtnaLean.BST.Variants.SpecSb_union_6
import EtnaLean.BST.Variants.SpecSf
/-!
# BST/union_6: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/BST/union_6/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_union_6`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace BST.Claims.union_6
open BST Tree BST.SpecLib Etna

structure Input where
  t1 : Tree
  t2 : Tree
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isBST x.t1 = true ∧ isBST x.t2 = true

section
open BST.SpecSb_union_6
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  Holds (prop_UnionValid x.t1 x.t2) ∧ (∀ k, Holds (prop_UnionPost x.t1 x.t2 k)) ∧
    Holds (prop_UnionModel x.t1 x.t2)
end

section
open BST.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  Holds (prop_UnionValid x.t1 x.t2) ∧ (∀ k, Holds (prop_UnionPost x.t1 x.t2 k)) ∧
    Holds (prop_UnionModel x.t1 x.t2)
end

/-! ## The blind predicate (verbatim) -/

/-- Every key of `t1` is strictly below every key of `t2` (true when either tree is empty). -/
def keysSeparated (t1 t2 : Tree) : Bool :=
  all (fun a => all (fun c => decide (a < c)) (keys t2)) (keys t1)

/-- b(x): some key of `t1` is at least some key of `t2`, i.e. the two trees' key ranges are not
separated with all of `t1` strictly below all of `t2`. -/
def member (x : Input) : Bool := !keysSeparated x.t1 x.t2


end BST.Claims.union_6
