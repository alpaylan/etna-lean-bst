import Basalt.PBT.Property
import EtnaLean.Runner
import EtnaLean.BST.Props
import BasaltBst.Gen
/-!
# ETNA BST: the workload's properties as Basalt properties

`tests gT p size` is `EtnaLean/BST/Strategies.lean`'s `tests` with Basalt in place of Plausible:
each property draws its arguments in its argument order, the trees from `gT` and every `Nat` from
`chooseNat 0 size` (as `Gen.chooseNat` does there), then evaluates the workload's property `p.X`:
`none` is `assume false` (a discard), `some b` is `check b`. A failure's message is the JSON array
of the inputs' `repr`s, in argument order, written as `Etna.runMain` writes its `counterexample`.
-/

namespace BasaltBst
open BST Basalt.PBT

/-- A Basalt tree generator, usable at any interpretation. -/
abbrev TreeGen := (G : Type → Type) → [Gen G] → G Tree

/-- A strategy: a named tree generator. -/
structure Strategy where
  name : String
  gen : TreeGen

def basaltDirect : Strategy := ⟨"basaltDirect", fun _ _ => Tree.genDirect keyLo keyHi⟩
def basaltByInsertion : Strategy := ⟨"basaltByInsertion", fun _ _ => Tree.genByInsertion keyLo keyHi (by decide)⟩

def strategies : List Strategy := [basaltDirect, basaltByInsertion]

/-- The property's result as a Basalt test: `none` discards, `some b` checks `b`. -/
def verdict [Gen G] (r : Option Bool) (inputs : Unit → List String) : PropM G Unit :=
  match r with
  | none => assume false
  | some b => check b ⟨fun _ => "[" ++ ", ".intercalate ((inputs ()).map Etna.jsonStr) ++ "]"⟩

/-- The property tests of one variant's properties `p`, under the tree generator `gT`. -/
def tests (gT : TreeGen) (p : Props) (size : Nat) : List (String × Property) :=
  let r {α : Type} [Repr α] (x : α) : String := reprStr x
  [("InsertValid", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size); let v ← generate (chooseNat 0 size)
      verdict (p.InsertValid t k v) fun _ => [r t, r k, r v]),
   ("DeleteValid", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size)
      verdict (p.DeleteValid t k) fun _ => [r t, r k]),
   ("UnionValid", fun G _ => do
      let t1 ← generate (gT G); let t2 ← generate (gT G)
      verdict (p.UnionValid t1 t2) fun _ => [r t1, r t2]),
   ("InsertPost", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size); let k' ← generate (chooseNat 0 size)
      let v ← generate (chooseNat 0 size)
      verdict (p.InsertPost t k k' v) fun _ => [r t, r k, r k', r v]),
   ("DeletePost", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size); let k' ← generate (chooseNat 0 size)
      verdict (p.DeletePost t k k') fun _ => [r t, r k, r k']),
   ("UnionPost", fun G _ => do
      let t ← generate (gT G); let t' ← generate (gT G); let k ← generate (chooseNat 0 size)
      verdict (p.UnionPost t t' k) fun _ => [r t, r t', r k]),
   ("InsertModel", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size); let v ← generate (chooseNat 0 size)
      verdict (p.InsertModel t k v) fun _ => [r t, r k, r v]),
   ("DeleteModel", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size)
      verdict (p.DeleteModel t k) fun _ => [r t, r k]),
   ("UnionModel", fun G _ => do
      let t ← generate (gT G); let t' ← generate (gT G)
      verdict (p.UnionModel t t') fun _ => [r t, r t']),
   ("InsertInsert", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size); let k' ← generate (chooseNat 0 size)
      let v ← generate (chooseNat 0 size); let v' ← generate (chooseNat 0 size)
      verdict (p.InsertInsert t k k' v v') fun _ => [r t, r k, r k', r v, r v']),
   ("InsertDelete", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size); let k' ← generate (chooseNat 0 size)
      let v ← generate (chooseNat 0 size)
      verdict (p.InsertDelete t k k' v) fun _ => [r t, r k, r k', r v]),
   ("InsertUnion", fun G _ => do
      let t ← generate (gT G); let t' ← generate (gT G); let k ← generate (chooseNat 0 size)
      let v ← generate (chooseNat 0 size)
      verdict (p.InsertUnion t t' k v) fun _ => [r t, r t', r k, r v]),
   ("DeleteInsert", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size); let k' ← generate (chooseNat 0 size)
      let v' ← generate (chooseNat 0 size)
      verdict (p.DeleteInsert t k k' v') fun _ => [r t, r k, r k', r v']),
   ("DeleteDelete", fun G _ => do
      let t ← generate (gT G); let k ← generate (chooseNat 0 size); let k' ← generate (chooseNat 0 size)
      verdict (p.DeleteDelete t k k') fun _ => [r t, r k, r k']),
   ("DeleteUnion", fun G _ => do
      let t ← generate (gT G); let t' ← generate (gT G); let k ← generate (chooseNat 0 size)
      verdict (p.DeleteUnion t t' k) fun _ => [r t, r t', r k]),
   ("UnionDeleteInsert", fun G _ => do
      let t ← generate (gT G); let t' ← generate (gT G); let k ← generate (chooseNat 0 size)
      let v ← generate (chooseNat 0 size)
      verdict (p.UnionDeleteInsert t t' k v) fun _ => [r t, r t', r k, r v]),
   ("UnionUnionIdem", fun G _ => do
      let t ← generate (gT G)
      verdict (p.UnionUnionIdem t) fun _ => [r t]),
   ("UnionUnionAssoc", fun G _ => do
      let t1 ← generate (gT G); let t2 ← generate (gT G); let t3 ← generate (gT G)
      verdict (p.UnionUnionAssoc t1 t2 t3) fun _ => [r t1, r t2, r t3])]

end BasaltBst
