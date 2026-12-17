import EtnaLean.Prop
import EtnaLean.BST.Base
/-!
# ETNA BST: the specification's reference functions

The functions of `workloads/Coq/BST/Src/Spec.v` that do not depend on the code under test:
the tree's keys and bindings, the BST invariant, and the list model. They are shared by every
variant (`Spec.lean` states the properties over a variant's code with them), so a claim about
the buggy and the fixed code speaks about the same `isBST`, `toList`, `L_find`, ...
-/

namespace BST.SpecLib
open BST Tree Etna

def keys : Tree → List Nat
  | E => []
  | T l k _ r => [k] ++ keys l ++ keys r

def all {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && all f xs

def Nat_gtb (n1 n2 : Nat) : Bool := !decide (n1 ≤ n2)

def isBST : Tree → Bool
  | E => true
  | T l k _ r =>
    isBST l && isBST r && all (Nat_gtb k) (keys l) && all (fun k2 => decide (k < k2)) (keys r)

def toList : Tree → List (Nat × Nat)
  | E => []
  | T l k v r => toList l ++ [(k, v)] ++ toList r

def deleteKey (k : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.filter (fun x => !decide (x.1 = k))

def L_insert (kv : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [kv]
  | (k, v) :: xs =>
    if kv.1 = k then (kv.1, kv.2) :: xs
    else if kv.1 < k then (kv.1, kv.2) :: (k, v) :: xs
    else (k, v) :: L_insert kv xs

def sorted : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | (k, _) :: (k', v') :: l'' => decide (k < k') && sorted ((k', v') :: l'')

def L_sort : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k, v) :: l' => L_insert (k, v) (L_sort l')

def L_find (k : Nat) (l : List (Nat × Nat)) : Option Nat :=
  match l.filter (fun x => decide (x.1 = k)) with
  | [] => none
  | (_, v) :: _ => some v

def L_unionBy (f : Nat → Nat → Nat) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], l2 => l2
  | (k, v) :: l1', l2 =>
    let l2' := deleteKey k l2
    let v' := match L_find k l2 with
      | none => v
      | some v' => f v v'
    L_insert (k, v') (L_unionBy f l1' l2')

def tree_eqb : Tree → Tree → Bool
  | E, E => true
  | T l k v r, T l' k' v' r' =>
    decide (k = k') && decide (v = v') && tree_eqb l l' && tree_eqb r r'
  | _, _ => false

/-- Equivalence of trees by their bindings: the Haskell workload's `t1 =~= t2 = toList t1 ==
toList t2` (`workloads/Haskell/BST/src/Spec.hs`).

**Deviation from Spec.v.** The Coq workload's metamorphic properties compare with `tree_eqb`, i.e.
by shape. Two correct BSTs with the same bindings can differ in shape, so under `tree_eqb` seven of
the nine fail on the correct code (`Findings.lean`), and ETNA's Coq task list uses them. Here they
compare with `=~=`, as the Haskell original does. `tree_eqb` is kept for that comparison. -/
def tree_equiv (t t' : Tree) : Bool := toList t ==? toList t'

def sizeBST (t : Tree) : Nat := (toList t).length

end BST.SpecLib
