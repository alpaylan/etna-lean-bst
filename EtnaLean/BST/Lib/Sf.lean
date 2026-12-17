import EtnaLean.BST.Lib.Tree
import EtnaLean.BST.Variants.SpecSf
/-!
# The correct BST code `Sf` against the specification

For the correct code (`Variants/Sf.lean`): every operation keeps the BST invariant, `find` is the
list lookup `L_find` of the in-order bindings, and each operation's bindings are its list model
(`L_insert`, `deleteKey`, `L_sort ∘ L_unionBy`). The last section proves the direct properties
of `Variants/SpecSf.lean` (the ones fix correctness uses) on every valid input.

Proof guide: `rocq-etna/bst/BstLib.v` and `BstSf.v`. Lookups and union use `Option.or`:
`(find k t1).or (find k t2)` is `find k t1` if that is `some`, else `find k t2`.
-/

namespace BST.Sf
open BST Tree BST.SpecLib

/-! ## `find` -/

/-- On a BST, `find` is the lookup in the in-order bindings. -/
theorem find_eq_L_find (k : Nat) {t : Tree} (h : isBST t = true) :
    find k t = L_find k (toList t) := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k' v r).mp h
    simp only [find, toList, List.append_assoc, List.singleton_append, L_find_append, L_find_cons]
    by_cases hlt : k < k'
    · have hnone : L_find k (toList r) = none :=
        L_find_toList_eq_none (fun x hx => by have := hrk x hx; omega)
      simp [hlt, ihl hl, hnone, Nat.ne_of_gt hlt]
    · have hnone : L_find k (toList l) = none :=
        L_find_toList_eq_none (fun x hx => by have := hlk x hx; omega)
      by_cases hgt : k' < k
      · simp [hlt, hgt, ihr hr, hnone, Nat.ne_of_lt hgt]
      · have hk : k' = k := by omega
        simp [hnone, hk]

/-- `find` is `none` off the keys (no invariant needed). -/
theorem find_eq_none_of_not_mem_keys {k : Nat} {t : Tree} (h : k ∉ keys t) : find k t = none := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    rw [mem_keys_T] at h
    simp only [find]
    split
    · exact ihl (fun hk => h (Or.inr (Or.inl hk)))
    · split
      · exact ihr (fun hk => h (Or.inr (Or.inr hk)))
      · exact absurd (by omega) (fun hk => h (Or.inl hk))

/-- On a BST, `find` is `some` exactly on the keys. -/
theorem find_isSome_iff_mem_keys (k : Nat) {t : Tree} (h : isBST t = true) :
    (∃ v, find k t = some v) ↔ k ∈ keys t := by
  rw [find_eq_L_find k h, ← Option.isSome_iff_exists, L_find_isSome_iff,
    mem_keys_iff_exists_mem_toList]

/-! ## `insert` -/

theorem mem_keys_insert {x k v : Nat} {t : Tree} (h : x ∈ keys (insert k v t)) :
    x = k ∨ x ∈ keys t := by
  induction t with
  | E => simpa [insert, keys] using h
  | T l k' v' r ihl ihr =>
    simp only [insert] at h
    split at h
    · rcases mem_keys_T.mp h with h | h | h
      · exact Or.inr (mem_keys_T.mpr (Or.inl h))
      · rcases ihl h with h | h
        · exact Or.inl h
        · exact Or.inr (mem_keys_T.mpr (Or.inr (Or.inl h)))
      · exact Or.inr (mem_keys_T.mpr (Or.inr (Or.inr h)))
    · split at h
      · rcases mem_keys_T.mp h with h | h | h
        · exact Or.inr (mem_keys_T.mpr (Or.inl h))
        · exact Or.inr (mem_keys_T.mpr (Or.inr (Or.inl h)))
        · rcases ihr h with h | h
          · exact Or.inl h
          · exact Or.inr (mem_keys_T.mpr (Or.inr (Or.inr h)))
      · exact Or.inr (mem_keys_T.mpr (mem_keys_T.mp h))

theorem isBST_insert (k v : Nat) {t : Tree} (h : isBST t = true) : isBST (insert k v t) = true := by
  induction t with
  | E => rfl
  | T l k' v' r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k' v' r).mp h
    simp only [insert]
    split
    · refine (isBST_T_iff _ _ _ _).mpr ⟨ihl hl, hr, fun x hx => ?_, hrk⟩
      rcases mem_keys_insert hx with rfl | hx
      · assumption
      · exact hlk x hx
    · split
      · refine (isBST_T_iff _ _ _ _).mpr ⟨hl, ihr hr, hlk, fun x hx => ?_⟩
        rcases mem_keys_insert hx with rfl | hx
        · assumption
        · exact hrk x hx
      · exact (isBST_T_iff _ _ _ _).mpr ⟨hl, hr, hlk, hrk⟩

/-- InsertPost's equation (no invariant needed). -/
theorem find_insert (k v k2 : Nat) (t : Tree) :
    find k2 (insert k v t) = if k = k2 then some v else find k2 t := by
  induction t with
  | E => grind [insert, find]
  | T l k' v' r ihl ihr => grind [insert, find]

theorem toList_insert (k v : Nat) {t : Tree} (h : isBST t = true) :
    toList (insert k v t) = L_insert (k, v) (deleteKey k (toList t)) := by
  apply eq_of_sorted_of_L_find_eq (sorted_toList (isBST_insert k v h))
    (sorted_L_insert _ (sorted_deleteKey k (sorted_toList h)))
  intro k2
  rw [← find_eq_L_find k2 (isBST_insert k v h), find_insert, L_find_L_insert, L_find_deleteKey,
    find_eq_L_find k2 h]
  split <;> rfl

/-! ## `join` -/

theorem toList_join (l r : Tree) : toList (join l r) = toList l ++ toList r := by
  induction l generalizing r with
  | E => rfl
  | T l1 k v r1 _ ihr =>
    cases r with
    | E => simp [join, toList]
    | T l2 k2 v2 r2 => simp [join, toList, ihr]

theorem mem_keys_join {x : Nat} {l r : Tree} : x ∈ keys (join l r) ↔ x ∈ keys l ∨ x ∈ keys r := by
  simp only [mem_keys_iff_mem_map_toList, toList_join, List.map_append, List.mem_append]

/-- Joining two BSTs, every key of the left one below every key of the right one, gives a BST. -/
theorem isBST_join {l r : Tree} (hl : isBST l = true) (hr : isBST r = true)
    (hlr : ∀ x ∈ keys l, ∀ y ∈ keys r, x < y) : isBST (join l r) = true := by
  induction l generalizing r with
  | E => exact hr
  | T l1 k v r1 _ ihr =>
    cases r with
    | E => exact hl
    | T l2 k2 v2 r2 =>
      obtain ⟨hl1, hr1, hl1k, hr1k⟩ := (isBST_T_iff l1 k v r1).mp hl
      obtain ⟨hl2, hr2, hl2k, hr2k⟩ := (isBST_T_iff l2 k2 v2 r2).mp hr
      -- Keys of the left tree are below the right tree's keys.
      have hk_r : ∀ y ∈ keys (T l2 k2 v2 r2), k < y := hlr k (mem_keys_T.mpr (Or.inl rfl))
      have hr1_k2 : ∀ x ∈ keys r1, x < k2 := fun x hx =>
        hlr x (mem_keys_T.mpr (Or.inr (Or.inr hx))) k2 (mem_keys_T.mpr (Or.inl rfl))
      have hjoin : isBST (join r1 l2) = true := ihr hr1 hl2 (fun x hx y hy =>
        hlr x (mem_keys_T.mpr (Or.inr (Or.inr hx))) y (mem_keys_T.mpr (Or.inr (Or.inl hy))))
      have hinner : isBST (T (join r1 l2) k2 v2 r2) = true := by
        refine (isBST_T_iff _ _ _ _).mpr ⟨hjoin, hr2, fun x hx => ?_, hr2k⟩
        rcases mem_keys_join.mp hx with hx | hx
        · exact hr1_k2 x hx
        · exact hl2k x hx
      simp only [join]
      refine (isBST_T_iff _ _ _ _).mpr ⟨hl1, hinner, hl1k, fun y hy => ?_⟩
      rcases mem_keys_T.mp hy with rfl | hy | hy
      · exact hk_r _ (mem_keys_T.mpr (Or.inl rfl))
      · rcases mem_keys_join.mp hy with hy | hy
        · exact hr1k y hy
        · exact hk_r y (mem_keys_T.mpr (Or.inr (Or.inl hy)))
      · exact hk_r y (mem_keys_T.mpr (Or.inr (Or.inr hy)))

/-! ## `delete` -/

theorem mem_keys_delete {x k : Nat} {t : Tree} (h : x ∈ keys (delete k t)) : x ∈ keys t := by
  induction t with
  | E => exact h
  | T l k' v r ihl ihr =>
    simp only [delete] at h
    split at h
    · rcases mem_keys_T.mp h with h | h | h
      · exact mem_keys_T.mpr (Or.inl h)
      · exact mem_keys_T.mpr (Or.inr (Or.inl (ihl h)))
      · exact mem_keys_T.mpr (Or.inr (Or.inr h))
    · split at h
      · rcases mem_keys_T.mp h with h | h | h
        · exact mem_keys_T.mpr (Or.inl h)
        · exact mem_keys_T.mpr (Or.inr (Or.inl h))
        · exact mem_keys_T.mpr (Or.inr (Or.inr (ihr h)))
      · exact mem_keys_T.mpr (Or.inr (mem_keys_join.mp h))

theorem isBST_delete (k : Nat) {t : Tree} (h : isBST t = true) : isBST (delete k t) = true := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k' v r).mp h
    simp only [delete]
    split
    · exact (isBST_T_iff _ _ _ _).mpr
        ⟨ihl hl, hr, fun x hx => hlk x (mem_keys_delete hx), hrk⟩
    · split
      · exact (isBST_T_iff _ _ _ _).mpr
          ⟨hl, ihr hr, hlk, fun x hx => hrk x (mem_keys_delete hx)⟩
      · exact isBST_join hl hr (fun x hx y hy => Nat.lt_trans (hlk x hx) (hrk y hy))

theorem toList_delete (k : Nat) {t : Tree} (h : isBST t = true) :
    toList (delete k t) = deleteKey k (toList t) := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k' v r).mp h
    simp only [delete, toList, deleteKey_append, deleteKey_cons, deleteKey_nil]
    by_cases hlt : k < k'
    · have hkeep : deleteKey k (toList r) = toList r :=
        deleteKey_toList_of_forall_ne (fun x hx => by have := hrk x hx; omega)
      simp [hlt, toList, ihl hl, hkeep, Nat.ne_of_gt hlt]
    · have hkeep : deleteKey k (toList l) = toList l :=
        deleteKey_toList_of_forall_ne (fun x hx => by have := hlk x hx; omega)
      by_cases hgt : k' < k
      · simp [hlt, hgt, toList, ihr hr, hkeep, Nat.ne_of_lt hgt]
      · have hk : k' = k := by omega
        subst hk
        have hkeep' : deleteKey k' (toList r) = toList r :=
          deleteKey_toList_of_forall_ne (fun x hx => by have := hrk x hx; omega)
        simp [hgt, toList_join, hkeep, hkeep']

theorem find_delete (k k2 : Nat) {t : Tree} (h : isBST t = true) :
    find k2 (delete k t) = if k = k2 then none else find k2 t := by
  rw [find_eq_L_find k2 (isBST_delete k h), toList_delete k h, L_find_deleteKey,
    find_eq_L_find k2 h]

/-! ## `below` and `above` -/

theorem mem_keys_of_mem_keys_below {x k : Nat} {t : Tree} (h : x ∈ keys (below k t)) :
    x ∈ keys t := by
  induction t with
  | E => exact h
  | T l k' v r ihl ihr =>
    simp only [below] at h
    split at h
    · exact mem_keys_T.mpr (Or.inr (Or.inl (ihl h)))
    · rcases mem_keys_T.mp h with h | h | h
      · exact mem_keys_T.mpr (Or.inl h)
      · exact mem_keys_T.mpr (Or.inr (Or.inl h))
      · exact mem_keys_T.mpr (Or.inr (Or.inr (ihr h)))

theorem mem_keys_of_mem_keys_above {x k : Nat} {t : Tree} (h : x ∈ keys (above k t)) :
    x ∈ keys t := by
  induction t with
  | E => exact h
  | T l k' v r ihl ihr =>
    simp only [above] at h
    split at h
    · exact mem_keys_T.mpr (Or.inr (Or.inr (ihr h)))
    · rcases mem_keys_T.mp h with h | h | h
      · exact mem_keys_T.mpr (Or.inl h)
      · exact mem_keys_T.mpr (Or.inr (Or.inl (ihl h)))
      · exact mem_keys_T.mpr (Or.inr (Or.inr h))

/-- On a BST, `below k` keeps only keys below `k`. -/
theorem lt_of_mem_keys_below {x k : Nat} {t : Tree} (ht : isBST t = true)
    (h : x ∈ keys (below k t)) : x < k := by
  induction t with
  | E => exact absurd h (mem_keys_E x)
  | T l k' v r ihl ihr =>
    obtain ⟨hl, hr, hlk, _⟩ := (isBST_T_iff l k' v r).mp ht
    simp only [below] at h
    split at h
    · exact ihl hl h
    · rcases mem_keys_T.mp h with rfl | h | h
      · omega
      · have := hlk x h; omega
      · exact ihr hr h

/-- On a BST, `above k` keeps only keys above `k`. -/
theorem lt_of_mem_keys_above {x k : Nat} {t : Tree} (ht : isBST t = true)
    (h : x ∈ keys (above k t)) : k < x := by
  induction t with
  | E => exact absurd h (mem_keys_E x)
  | T l k' v r ihl ihr =>
    obtain ⟨hl, hr, _, hrk⟩ := (isBST_T_iff l k' v r).mp ht
    simp only [above] at h
    split at h
    · exact ihr hr h
    · rcases mem_keys_T.mp h with rfl | h | h
      · omega
      · exact ihl hl h
      · have := hrk x h; omega

theorem isBST_below (k : Nat) {t : Tree} (h : isBST t = true) : isBST (below k t) = true := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k' v r).mp h
    simp only [below]
    split
    · exact ihl hl
    · exact (isBST_T_iff _ _ _ _).mpr
        ⟨hl, ihr hr, hlk, fun x hx => hrk x (mem_keys_of_mem_keys_below hx)⟩

theorem isBST_above (k : Nat) {t : Tree} (h : isBST t = true) : isBST (above k t) = true := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k' v r).mp h
    simp only [above]
    split
    · exact ihr hr
    · exact (isBST_T_iff _ _ _ _).mpr
        ⟨ihl hl, hr, fun x hx => hlk x (mem_keys_of_mem_keys_above hx), hrk⟩

/-- `below k` keeps the lookups below `k` (no invariant needed). -/
theorem find_below (k k2 : Nat) (t : Tree) :
    find k2 (below k t) = if k2 < k then find k2 t else none := by
  induction t with
  | E => grind [below, find]
  | T l k' v r ihl ihr => grind [below, find]

/-- `above k` keeps the lookups above `k` (no invariant needed). -/
theorem find_above (k k2 : Nat) (t : Tree) :
    find k2 (above k t) = if k < k2 then find k2 t else none := by
  induction t with
  | E => grind [above, find]
  | T l k' v r ihl ihr => grind [above, find]

/-! ## `union_` and `union` -/

theorem union_succ_T_T (l : Tree) (k v : Nat) (r l' : Tree) (k' v' : Nat) (r' : Tree) (f : Nat) :
    union_ (T l k v r) (T l' k' v' r') (f + 1) =
      T (union_ l (below k (T l' k' v' r')) f) k v (union_ r (above k (T l' k' v' r')) f) := rfl

theorem mem_keys_union_ {x : Nat} {a b : Tree} {f : Nat} (h : x ∈ keys (union_ a b f)) :
    x ∈ keys a ∨ x ∈ keys b := by
  induction f generalizing a b with
  | zero => simp [union_, keys] at h
  | succ f ih =>
    cases a with
    | E => exact Or.inr h
    | T l k v r =>
      cases b with
      | E => exact Or.inl h
      | T l' k' v' r' =>
        rw [union_succ_T_T] at h
        rcases mem_keys_T.mp h with h | h | h
        · exact Or.inl (mem_keys_T.mpr (Or.inl h))
        · rcases ih h with h | h
          · exact Or.inl (mem_keys_T.mpr (Or.inr (Or.inl h)))
          · exact Or.inr (mem_keys_of_mem_keys_below h)
        · rcases ih h with h | h
          · exact Or.inl (mem_keys_T.mpr (Or.inr (Or.inr h)))
          · exact Or.inr (mem_keys_of_mem_keys_above h)

theorem isBST_union_ {a b : Tree} {f : Nat} (ha : isBST a = true) (hb : isBST b = true)
    (hf : size a < f) : isBST (union_ a b f) = true := by
  induction a generalizing b f with
  | E =>
    cases f with
    | zero => exact absurd hf (Nat.lt_irrefl 0)
    | succ f => exact hb
  | T l k v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k v r).mp ha
    cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      cases b with
      | E => exact ha
      | T l' k' v' r' =>
        simp only [size] at hf
        rw [union_succ_T_T]
        refine (isBST_T_iff _ _ _ _).mpr
          ⟨ihl hl (isBST_below k hb) (by omega), ihr hr (isBST_above k hb) (by omega),
            fun x hx => ?_, fun x hx => ?_⟩
        · rcases mem_keys_union_ hx with hx | hx
          · exact hlk x hx
          · exact lt_of_mem_keys_below hb hx
        · rcases mem_keys_union_ hx with hx | hx
          · exact hrk x hx
          · exact lt_of_mem_keys_above hb hx

/-- Union's lookups prefer the left tree (no invariant needed, only enough fuel). -/
theorem find_union_ (k : Nat) {a b : Tree} {f : Nat} (hf : size a < f) :
    find k (union_ a b f) = (find k a).or (find k b) := by
  induction a generalizing b f with
  | E =>
    cases f with
    | zero => exact absurd hf (Nat.lt_irrefl 0)
    | succ f => rfl
  | T l k' v r ihl ihr =>
    cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      cases b with
      | E =>
        show find k (T l k' v r) = (find k (T l k' v r)).or none
        cases find k (T l k' v r) <;> rfl
      | T l' k'' v' r' =>
        simp only [size] at hf
        rw [union_succ_T_T]
        have hl := ihl (b := below k' (T l' k'' v' r')) (f := f) (by omega)
        have hr := ihr (b := above k' (T l' k'' v' r')) (f := f) (by omega)
        simp only [find, hl, hr, find_below, find_above]
        grind

theorem toList_union_ {a b : Tree} {f : Nat} (ha : isBST a = true) (hb : isBST b = true)
    (hf : size a < f) :
    toList (union_ a b f) = L_sort (L_unionBy (fun x _ => x) (toList a) (toList b)) := by
  have hu := isBST_union_ ha hb hf
  apply eq_of_sorted_of_L_find_eq (sorted_toList hu) (sorted_L_sort _)
  intro k
  rw [← find_eq_L_find k hu, find_union_ k hf, L_find_L_sort, L_find_L_unionBy_left,
    find_eq_L_find k ha, find_eq_L_find k hb]

theorem isBST_union {a b : Tree} (ha : isBST a = true) (hb : isBST b = true) (hf : size a < fuel) :
    isBST (union a b) = true :=
  isBST_union_ ha hb hf

theorem find_union (k : Nat) {a b : Tree} (hf : size a < fuel) :
    find k (union a b) = (find k a).or (find k b) :=
  find_union_ k hf

theorem toList_union {a b : Tree} (ha : isBST a = true) (hb : isBST b = true)
    (hf : size a < fuel) :
    toList (union a b) = L_sort (L_unionBy (fun x _ => x) (toList a) (toList b)) :=
  toList_union_ ha hb hf

end BST.Sf

/-! ## The properties of `SpecSf` on valid inputs -/

namespace BST.SpecSf
open BST Tree BST.SpecLib BST.Sf Etna

theorem eqb_self {α : Type} [DecidableEq α] (a : α) : (a ==? a) = true := by simp [eqb]

theorem prop_InsertPost_valid {t : Tree} (h : isBST t = true) (k k2 v : Nat) :
    prop_InsertPost t k k2 v = some true := by
  simp only [prop_InsertPost, implies, h, find_insert, eqb_self, ite_true]

theorem prop_InsertModel_valid {t : Tree} (h : isBST t = true) (k v : Nat) :
    prop_InsertModel t k v = some true := by
  simp only [prop_InsertModel, implies, h, toList_insert k v h, eqb_self, ite_true]

theorem prop_DeletePost_valid {t : Tree} (h : isBST t = true) (k k2 : Nat) :
    prop_DeletePost t k k2 = some true := by
  simp only [prop_DeletePost, implies, h, find_delete k k2 h, eqb_self, ite_true]

theorem prop_DeleteModel_valid {t : Tree} (h : isBST t = true) (k : Nat) :
    prop_DeleteModel t k = some true := by
  simp only [prop_DeleteModel, implies, h, toList_delete k h, eqb_self, ite_true]

theorem prop_UnionValid_valid {t1 t2 : Tree} (h1 : isBST t1 = true) (h2 : isBST t2 = true)
    (hf : Sf.size t1 < fuel) : prop_UnionValid t1 t2 = some true := by
  simp only [prop_UnionValid, implies, h1, h2, isBST_union h1 h2 hf, Bool.and_self, ite_true]

theorem prop_UnionPost_valid {t1 t2 : Tree} (h1 : isBST t1 = true) (_h2 : isBST t2 = true)
    (hf : Sf.size t1 < fuel) (k : Nat) : prop_UnionPost t1 t2 k = some true := by
  simp only [prop_UnionPost, implies, h1, ite_true, find_union k hf]
  cases find k t1 <;> cases find k t2 <;> simp [eqb_self]

theorem prop_UnionModel_valid {t1 t2 : Tree} (h1 : isBST t1 = true) (h2 : isBST t2 = true)
    (hf : Sf.size t1 < fuel) : prop_UnionModel t1 t2 = some true := by
  simp only [prop_UnionModel, implies, h1, h2, toList_union h1 h2 hf, eqb_self, Bool.and_self,
    ite_true]

end BST.SpecSf
