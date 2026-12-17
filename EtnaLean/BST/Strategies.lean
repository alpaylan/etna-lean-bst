import Plausible
import EtnaLean.Test
import EtnaLean.BST.Props
/-!
# ETNA BST: generator strategies and the property tests

Ports of `workloads/Coq/BST/Strategies/`:
- `bespoke`: `BespokeGenerator.v`'s `gen_bst 5 0 40`, which generates BSTs only;
- `typeBased`: `TypeBasedGenerator.v`, a derived generator (Plausible's `deriving Arbitrary`;
  QuickChick's `Derive Arbitrary` there).

In both, every `nat` argument is QuickChick's `arbitrary`: uniform in `[0, size]`
(`Gen.chooseNat`). The tests take the trees from the strategy and the numbers from `arbitrary`,
in the argument order of the `test_prop_*` definitions.
-/

namespace BST.Strategies
open Plausible BST Tree Etna

deriving instance Arbitrary for Tree
deriving instance Shrinkable for Tree

/-- `gen_bst s lo hi`: a BST with keys in the open interval `(lo, hi)`. -/
def genBst : Nat → Nat → Nat → Gen Tree
  | 0, _, _ => pure E
  | s + 1, lo, hi =>
    if h : 2 ≤ hi - lo then
      Gen.frequency (pure E)
        [(1, pure E),
         (s + 1, do
           let k ← Gen.choose Nat (lo + 1) (hi - 1) (by omega)
           let v ← Gen.chooseNat
           let l ← genBst s lo k
           let r ← genBst s k hi
           pure (T l k v r))]
    else pure E

def bespoke : Strategy Tree := ⟨"bespoke", genBst 5 0 40⟩
def typeBased : Strategy Tree := ⟨"typeBased", Arbitrary.arbitrary⟩

def strategies : List (Strategy Tree) := [bespoke, typeBased]

/-- The property tests of one variant, under one strategy. -/
def tests (s : Strategy Tree) (p : Props) : List (String × Test) :=
  let gT := s.gen
  let gN := Gen.chooseNat
  [("InsertValid", forAll gT fun t => forAll gN fun k => forAll gN fun v => check (p.InsertValid t k v)),
   ("DeleteValid", forAll gT fun t => forAll gN fun k => check (p.DeleteValid t k)),
   ("UnionValid", forAll gT fun t1 => forAll gT fun t2 => check (p.UnionValid t1 t2)),
   ("InsertPost", forAll gT fun t => forAll gN fun k => forAll gN fun k' => forAll gN fun v =>
      check (p.InsertPost t k k' v)),
   ("DeletePost", forAll gT fun t => forAll gN fun k => forAll gN fun k' => check (p.DeletePost t k k')),
   ("UnionPost", forAll gT fun t => forAll gT fun t' => forAll gN fun k => check (p.UnionPost t t' k)),
   ("InsertModel", forAll gT fun t => forAll gN fun k => forAll gN fun v => check (p.InsertModel t k v)),
   ("DeleteModel", forAll gT fun t => forAll gN fun k => check (p.DeleteModel t k)),
   ("UnionModel", forAll gT fun t => forAll gT fun t' => check (p.UnionModel t t')),
   ("InsertInsert", forAll gT fun t => forAll gN fun k => forAll gN fun k' => forAll gN fun v =>
      forAll gN fun v' => check (p.InsertInsert t k k' v v')),
   ("InsertDelete", forAll gT fun t => forAll gN fun k => forAll gN fun k' => forAll gN fun v =>
      check (p.InsertDelete t k k' v)),
   ("InsertUnion", forAll gT fun t => forAll gT fun t' => forAll gN fun k => forAll gN fun v =>
      check (p.InsertUnion t t' k v)),
   ("DeleteInsert", forAll gT fun t => forAll gN fun k => forAll gN fun k' => forAll gN fun v' =>
      check (p.DeleteInsert t k k' v')),
   ("DeleteDelete", forAll gT fun t => forAll gN fun k => forAll gN fun k' => check (p.DeleteDelete t k k')),
   ("DeleteUnion", forAll gT fun t => forAll gT fun t' => forAll gN fun k => check (p.DeleteUnion t t' k)),
   ("UnionDeleteInsert", forAll gT fun t => forAll gT fun t' => forAll gN fun k => forAll gN fun v =>
      check (p.UnionDeleteInsert t t' k v)),
   ("UnionUnionIdem", forAll gT fun t => check (p.UnionUnionIdem t)),
   ("UnionUnionAssoc", forAll gT fun t1 => forAll gT fun t2 => forAll gT fun t3 =>
      check (p.UnionUnionAssoc t1 t2 t3))]

end BST.Strategies
