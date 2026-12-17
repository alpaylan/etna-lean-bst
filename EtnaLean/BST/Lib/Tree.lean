import EtnaLean.BST.Lib.AList
/-!
# Trees of the BST specification: keys, bindings and the BST invariant

Facts about `keys`, `isBST` and `toList` of `SpecLib.lean`, for any tree (no code under test).
-/

namespace BST.SpecLib
open BST Tree

theorem mem_keys_E (x : Nat) : x ∉ keys E := by simp [keys]

theorem mem_keys_T {x : Nat} {l : Tree} {k v : Nat} {r : Tree} :
    x ∈ keys (T l k v r) ↔ x = k ∨ x ∈ keys l ∨ x ∈ keys r := by
  simp [keys]

/-- The BST invariant at a node, as a proposition. -/
theorem isBST_T_iff (l : Tree) (k v : Nat) (r : Tree) :
    isBST (T l k v r) = true ↔
      isBST l = true ∧ isBST r = true ∧ (∀ x ∈ keys l, x < k) ∧ (∀ x ∈ keys r, k < x) := by
  simp [isBST, all_eq_true, Nat_gtb, and_assoc]

/-- The keys of a tree are the keys of its bindings (`keys` lists them in pre-order, `toList` in
order, so only membership agrees). -/
theorem mem_keys_iff_mem_map_toList (x : Nat) (t : Tree) :
    x ∈ keys t ↔ x ∈ (toList t).map Prod.fst := by
  induction t with
  | E => simp [keys, toList]
  | T l k v r ihl ihr =>
    rw [mem_keys_T, ihl, ihr]
    simp only [toList, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem mem_keys_iff_exists_mem_toList (x : Nat) (t : Tree) :
    x ∈ keys t ↔ ∃ v, (x, v) ∈ toList t := by
  rw [mem_keys_iff_mem_map_toList]
  simp

theorem mem_keys_of_mem_toList {p : Nat × Nat} {t : Tree} (h : p ∈ toList t) : p.1 ∈ keys t :=
  (mem_keys_iff_exists_mem_toList _ _).mpr ⟨p.2, h⟩

/-- A key absent from the tree is absent from its bindings. -/
theorem L_find_toList_eq_none {k : Nat} {t : Tree} (h : ∀ x ∈ keys t, x ≠ k) :
    L_find k (toList t) = none :=
  L_find_eq_none (fun p hp => h p.1 (mem_keys_of_mem_toList hp))

theorem deleteKey_toList_of_forall_ne {k : Nat} {t : Tree} (h : ∀ x ∈ keys t, x ≠ k) :
    deleteKey k (toList t) = toList t :=
  deleteKey_of_forall_ne (fun p hp => h p.1 (mem_keys_of_mem_toList hp))

/-- The in-order bindings of a BST are sorted by key. -/
theorem sorted_toList {t : Tree} (h : isBST t = true) : sorted (toList t) = true := by
  induction t with
  | E => rfl
  | T l k v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k v r).mp h
    simp only [toList, List.append_assoc, List.singleton_append]
    apply sorted_append (ihl hl)
    · exact (sorted_cons_iff _ _).mpr ⟨ihr hr, fun q hq => hrk q.1 (mem_keys_of_mem_toList hq)⟩
    · intro p hp q hq
      have hpk := hlk p.1 (mem_keys_of_mem_toList hp)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hpk
      · exact Nat.lt_trans hpk (hrk q.1 (mem_keys_of_mem_toList hq))

end BST.SpecLib
