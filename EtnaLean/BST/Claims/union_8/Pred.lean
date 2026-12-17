import EtnaLean.BST.Variants.Sb_union_8
import EtnaLean.BST.Variants.SpecSb_union_8
import EtnaLean.BST.Variants.SpecSf
/-!
# BST/union_8: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/BST/union_8/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_union_8`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace BST.Claims.union_8
open BST Tree BST.SpecLib Etna

structure Input where
  t1 : Tree
  t2 : Tree
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isBST x.t1 = true ∧ isBST x.t2 = true

section
open BST.SpecSb_union_8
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

/-- The keys of the proper ancestors of key `k` in `t`, root first: the nodes a search for `k`
passes through before reaching it (all of them, if `k` is absent). -/
def pathTo (k : Nat) : Tree → List Nat
  | E => []
  | T l k' _ r => if k < k' then k' :: pathTo k l else if k' < k then k' :: pathTo k r else []

/-- The two lists with their longest common prefix removed. -/
def dropCommonPrefix : List Nat → List Nat → List Nat × List Nat
  | a :: as, b :: bs => if a = b then dropCommonPrefix as bs else (a :: as, b :: bs)
  | as, bs => (as, bs)

/-- Some key of `pb` that is not in `pa` is larger than every key of `pa` that is not in `pb`
(the largest key of the symmetric difference belongs to `pb`). -/
def topOfDifferenceIn (pa pb : List Nat) : Bool :=
  pb.any fun b => !pa.contains b && pa.all fun a => pb.contains a || decide (a < b)

/-- Right-turn shape at key `k`: `pb` (the rest of `k`'s path in `t2`) turns only right
(every key `< k`), and either `pa` (the rest of `k`'s path in `t1`) turns left somewhere (some
key `> k`) or the largest key on only one of the two paths is on `pb`. -/
def rightTurnShape (k : Nat) (pa pb : List Nat) : Bool :=
  pb.all (fun b => decide (b < k)) &&
    (pa.any (fun a => decide (k < a)) || topOfDifferenceIn pa pb)

/-- Left-turn shape at key `k`: `pb` is a single key `b > k`, `pa` turns only left (every key
`> k`), and the first key of `pa` is larger than `b`. -/
def leftTurnShape (k : Nat) : List Nat → List Nat → Bool
  | a :: as, [b] => decide (k < b) && decide (b < a) && (a :: as).all (fun a' => decide (k < a'))
  | _, _ => false

/-- The search paths to `k` in `t1` and `t2`, with their common prefix removed, have one of the
two shapes above. -/
def t2ShapeAt (t1 t2 : Tree) (k : Nat) : Bool :=
  let (pa, pb) := dropCommonPrefix (pathTo k t1) (pathTo k t2)
  rightTurnShape k pa pb || leftTurnShape k pa pb

/-- b(x): some key `k` of `t1` is also in `t2` with a different value, and the two search paths
to `k` have the shape `t2ShapeAt`. -/
def member (x : Input) : Bool :=
  (keys x.t1).any fun k =>
    (keys x.t2).contains k && L_find k (toList x.t1) != L_find k (toList x.t2) && t2ShapeAt x.t1 x.t2 k


end BST.Claims.union_8
