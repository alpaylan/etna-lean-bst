import EtnaLean.BST.Variants.Sb_delete_5
import EtnaLean.BST.Variants.SpecSb_delete_5
import EtnaLean.BST.Variants.SpecSf
/-!
# BST/delete_5: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/BST/delete_5/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_delete_5`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace BST.Claims.delete_5
open BST Tree BST.SpecLib Etna

structure Input where
  t : Tree
  k : Nat
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isBST x.t = true

section
open BST.SpecSb_delete_5
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  (∀ k2, Holds (prop_DeletePost x.t x.k k2)) ∧ Holds (prop_DeleteModel x.t x.k)
end

section
open BST.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  (∀ k2, Holds (prop_DeletePost x.t x.k k2)) ∧ Holds (prop_DeleteModel x.t x.k)
end

/-! ## The blind predicate (verbatim) -/

/-- `k` is a key of `t` but not its root key: it lies strictly inside the left or right
subtree. -/
def presentBelowRoot (k : Nat) : Tree → Bool
  | E => false
  | T l k' _ r => !decide (k = k') && (keys l ++ keys r).contains k

/-- b(x): the key to delete is in the tree, but not at the root. -/
def member (x : Input) : Bool := presentBelowRoot x.k x.t


end BST.Claims.delete_5
