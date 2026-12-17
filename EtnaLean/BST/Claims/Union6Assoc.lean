import EtnaLean.BST.Variants.SpecSb_union_6
/-!
# The ETNA task `union_6` / UnionUnionAssoc cannot be found (with bindings equivalence)

Mutant `union_6` merges two non-empty trees as `T l k v (T (union_ r l' f') k' v' r')`, which
concatenates their in-order lists: `toList (union_ a b f) = toList a ++ toList b` whenever the
fuel exceeds the two sizes. List append is associative, so `UnionUnionAssoc` (trees compared by
their bindings, as in ETNA's Haskell workload) holds on `union_6` at every input whose sizes are
below the fuel (`fuel = 100000`).

ETNA's task list (`tool/benchtool/Tasks.py`) includes this pair, so under the Haskell equivalence
it is a task no strategy can solve. (Our campaign: 0 failures in 2.4·10^7 bespoke tests.)
-/

namespace BST.Claims.Union6Assoc
open BST Tree BST.Sb_union_6 BST.SpecLib BST.SpecSb_union_6

theorem size_eq_length (t : Tree) : size t = (toList t).length := by
  induction t with
  | E => rfl
  | T l k v r ihl ihr => simp [size, toList, ihl, ihr]; omega

theorem toList_union_ : ∀ (f : Nat) (a b : Tree), size a + size b < f →
    toList (union_ a b f) = toList a ++ toList b := by
  intro f
  induction f with
  | zero => intro a b h; omega
  | succ f ih =>
    intro a b h
    cases a with
    | E => simp [union_, toList]
    | T l k v r =>
      cases b with
      | E => simp [union_, toList]
      | T l' k' v' r' =>
        simp only [size] at h
        simp only [union_, toList, ih r l' (by omega), List.append_assoc, List.cons_append,
          List.nil_append]

theorem toList_union (a b : Tree) (h : size a + size b < fuel) :
    toList (union a b) = toList a ++ toList b := toList_union_ fuel a b h

/-- On `union_6`, UnionUnionAssoc never fails while the three sizes together stay below the
fuel. -/
theorem unionUnionAssoc_holds (t1 t2 t3 : Tree) (h : size t1 + size t2 + size t3 < fuel) :
    Etna.Holds (prop_UnionUnionAssoc t1 t2 t3) := by
  have h12 := toList_union t1 t2 (by omega)
  have hs12 : size (union t1 t2) = size t1 + size t2 := by
    rw [size_eq_length, h12, List.length_append, ← size_eq_length, ← size_eq_length]
  have h23 := toList_union t2 t3 (by omega)
  have hs23 : size (union t2 t3) = size t2 + size t3 := by
    rw [size_eq_length, h23, List.length_append, ← size_eq_length, ← size_eq_length]
  have hl := toList_union (union t1 t2) t3 (by omega)
  have hr := toList_union t1 (union t2 t3) (by omega)
  simp only [prop_UnionUnionAssoc, tree_equiv, Etna.implies, Etna.eqb, Etna.Holds, hl, hr, h12, h23,
    List.append_assoc]
  split <;> simp

end BST.Claims.Union6Assoc
