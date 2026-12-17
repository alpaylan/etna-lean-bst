import EtnaLean.BST.Variants.Sb_insert_2
import EtnaLean.BST.Variants.SpecSb_insert_2
import EtnaLean.BST.Variants.SpecSf
/-!
# BST/insert_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/BST/insert_2/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_insert_2`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace BST.Claims.insert_2
open BST Tree BST.SpecLib Etna

structure Input where
  t : Tree
  k : Nat
  v : Nat
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isBST x.t = true

section
open BST.SpecSb_insert_2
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

/-- The bindings on the left spine of `t` (root, root's left child, its left child, ...), root
first. In a BST their keys strictly decrease. -/
def leftSpine : Tree → List (Nat × Nat)
  | E => []
  | T l k v _ => (k, v) :: leftSpine l

/-- The left-spine binding with the greatest key `≤ k` (the first one, since spine keys
decrease), if any. -/
def spineFloor (k : Nat) (t : Tree) : Option (Nat × Nat) :=
  (leftSpine t).find? (fun p => decide (p.1 ≤ k))

/-- Inserting `(k, v)` already present in `t` with value `v`, and rebinding `m` to `v` when it is
already bound to `v`, would leave `t`'s bindings unchanged: the bug's effect is invisible. -/
def masked (x : Input) (w : Nat) : Bool :=
  decide (w = x.v) && decide (L_find x.k (toList x.t) = some x.v)

/-- b(x): the greatest left-spine key `m ≤ k` exists and is strictly less than `k`, and the
failure is not masked (`m`'s value already `v` and `k` already bound to `v` in `t`). -/
def member (x : Input) : Bool :=
  match spineFloor x.k x.t with
  | none => false
  | some (m, w) => decide (m < x.k) && !masked x w


end BST.Claims.insert_2
