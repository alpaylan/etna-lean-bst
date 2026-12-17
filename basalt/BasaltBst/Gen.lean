import Basalt.Combinators
import EtnaLean.BST.Impl
/-!
# ETNA BST: Basalt generators for trees

Ported from Michael Hicks' Lean + Basalt BST workload,
https://github.com/mwhicks1/etna-lean-bst-basalt at commit 918e11b (`Bst/Gen.lean`:
`Tree.genDirect`, `Tree.genByInsertion`), to this workload's `BST.Tree` (`E` / `T l k v r`).
The code is that file's, in namespace `BasaltBst`, with `.leaf` / `.node` renamed to `E` / `T` and
`t.insert k v` written `BST.Impl.insert k v t`; its `Tree.gen` (the choice by strategy name) is
`BasaltBst.strategies` (`Props.lean`).

- `genDirect lo hi`: a tree with keys in `[lo, hi]` and values in `[0, 99]`. `k - 1` is `Nat`
  subtraction, as there: for `k = 0` the left subtree's range is `[lo, 0]`, so it may repeat key `0`
  (a tree that is not a BST, which the properties discard).
- `genByInsertion lo hi`: `listOf` key-value pairs (keys in `[lo, hi]`, values in `[0, 99]`) inserted
  into `E` with the active `Impl.insert`, so with a mutant's `insert` when one is active (as there:
  `t.insert` is the implementation under test).
-/

namespace BasaltBst
open BST Tree

def valueBound : Nat := 99
def keyLo : Nat := 0
def keyHi : Nat := 20

def Tree.genDirect [Gen G] (lo hi : Nat) : G Tree := do
  if h : lo > hi then
    return E
  else
    frequency! [
      (1, fun () => pure E),
      (1, fun () => do
        let k ← chooseNat lo hi (by omega)
        let v ← chooseNat 0 valueBound (by omega)
        let l ← Tree.genDirect lo (k - 1)
        let r ← Tree.genDirect (k + 1) hi
        return T l k v r)
    ] (by simp)
partial_fixpoint

def Tree.genByInsertion [Gen G] (lo hi : Nat) (h : lo ≤ hi := by gen_side_condition) : G Tree := do
  let kvs ← listOf (do
    let k ← chooseNat lo hi h
    let v ← chooseNat 0 valueBound (by omega)
    pure (k, v))
  pure (kvs.foldl (fun t (k, v) => BST.Impl.insert k v t) E)

end BasaltBst
