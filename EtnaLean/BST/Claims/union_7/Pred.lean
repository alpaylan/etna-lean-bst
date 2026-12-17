import EtnaLean.BST.Variants.Sb_union_7
import EtnaLean.BST.Variants.SpecSb_union_7
import EtnaLean.BST.Variants.SpecSf
/-!
# BST/union_7: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/BST/union_7/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_union_7`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace BST.Claims.union_7
open BST Tree BST.SpecLib Etna

structure Input where
  t1 : Tree
  t2 : Tree
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isBST x.t1 = true ∧ isBST x.t2 = true

section
open BST.SpecSb_union_7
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

/-- Some key of `t` is at most `k`. -/
def hasKeyLe (k : Nat) (t : Tree) : Bool := (keys t).any (fun j => decide (j ≤ k))

/-- Some key of `t` is at least `k`. -/
def hasKeyGe (k : Nat) (t : Tree) : Bool := (keys t).any (fun j => decide (k ≤ j))

/-- The root of `s` is smaller than the root of `b` (`ks < kb`), and the two root keys do not
separate the trees: the left subtree of `b` has a key `≤ ks`, or the right subtree of `s` has a
key `≥ kb`. (For BSTs: `b` has a key `≤ ks` or `s` has a key `≥ kb`.) -/
def rootsCross : Tree → Tree → Bool
  | T _ ks _ rs, T lb kb _ _ => decide (ks < kb) && (hasKeyLe ks lb || hasKeyGe kb rs)
  | _, _ => false

/-- b(x): both trees are non-empty, their root keys differ, and the two roots do not separate
the trees (`rootsCross`, with either tree as the one with the smaller root). -/
def member (x : Input) : Bool := rootsCross x.t1 x.t2 || rootsCross x.t2 x.t1


end BST.Claims.union_7
