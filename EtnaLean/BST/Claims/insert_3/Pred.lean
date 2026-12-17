import EtnaLean.BST.Variants.Sb_insert_3
import EtnaLean.BST.Variants.SpecSb_insert_3
import EtnaLean.BST.Variants.SpecSf
/-!
# BST/insert_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/BST/insert_3/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_insert_3`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace BST.Claims.insert_3
open BST Tree BST.SpecLib Etna

structure Input where
  t : Tree
  k : Nat
  v : Nat
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isBST x.t = true

section
open BST.SpecSb_insert_3
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧ Holds (prop_InsertModel x.t x.k x.v)
end

section
open BST.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧ Holds (prop_InsertModel x.t x.k x.v)
end

/-! ## The blind predicate (verbatim) -/

/-- Some node of `t` has key `k` and a value different from `v`. -/
def boundToOther (k v : Nat) : Tree → Bool
  | E => false
  | T l k' v' r => (decide (k' = k) && decide (v' ≠ v)) || boundToOther k v l || boundToOther k v r

/-- b(x): the key being inserted is already in the tree, bound to a different value. -/
def member (x : Input) : Bool := boundToOther x.k x.v x.t


end BST.Claims.insert_3
