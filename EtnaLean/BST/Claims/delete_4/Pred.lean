import EtnaLean.BST.Variants.Sb_delete_4
import EtnaLean.BST.Variants.SpecSb_delete_4
import EtnaLean.BST.Variants.SpecSf
/-!
# BST/delete_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/BST/delete_4/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_delete_4`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace BST.Claims.delete_4
open BST Tree BST.SpecLib Etna

structure Input where
  t : Tree
  k : Nat
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isBST x.t = true

section
open BST.SpecSb_delete_4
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

/-- The tree is a node whose root key differs from `k` (so the root binding is not the one
being deleted). -/
def rootKeyDiffers (k : Nat) : Tree → Bool
  | E => false
  | T _ k' _ _ => k != k'

/-- b(x): the tree is non-empty and `x.k` is not its root key. -/
def member (x : Input) : Bool := rootKeyDiffers x.k x.t


end BST.Claims.delete_4
