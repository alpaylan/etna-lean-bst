import EtnaLean.BST.Claims.insert_1.Pred
import EtnaLean.BST.Lib.Sf
/-!
# BST/insert_1: bug soundness, fix correctness and fix soundness

S = `insert x.k x.v x.t`. The mutant `Sb_insert_1.insert` returns the singleton `T E k v E` on
every tree, so it loses every old binding. b = `member`: the tree holds a key other than `k`.

All three claims are proved as stated. Fix soundness needs `Valid`: on the non-BST
`T (T E k a E) k b E` (every key is `k`, so b is false) the two codes differ.
-/

namespace BST.Claims.insert_1
open BST Tree BST.SpecLib Etna

/-! ## The buggy code -/

/-- The mutant's insert ignores its input tree. -/
theorem sb_insert_eq (k v : Nat) (t : Tree) : Sb_insert_1.insert k v t = T E k v E := by
  cases t <;> rfl

/-- The mutant's `find` is the correct one (the mutation is in `insert` only). -/
theorem sb_find_eq (k : Nat) (t : Tree) : Sb_insert_1.find k t = Sf.find k t := by
  induction t with
  | E => rfl
  | T l k' v' r ihl ihr => simp only [Sb_insert_1.find, Sf.find, ihl, ihr]

/-! ## The predicate b -/

theorem member_eq_true_iff (x : Input) : member x = true ↔ ∃ k2 ∈ keys x.t, k2 ≠ x.k := by
  simp [member, hasKeyOtherThan, List.any_eq_true]

theorem member_eq_false_iff (x : Input) : member x = false ↔ ∀ k2 ∈ keys x.t, k2 = x.k := by
  simp [member, hasKeyOtherThan, List.any_eq_false]

/-- A BST whose keys are all `k` is empty or the single node at `k`. -/
theorem eq_E_or_single_of_keys_eq {t : Tree} {k : Nat} (hv : isBST t = true)
    (h : ∀ k2 ∈ keys t, k2 = k) : t = E ∨ ∃ v', t = T E k v' E := by
  cases t with
  | E => exact Or.inl rfl
  | T l k' v' r =>
    obtain ⟨_, _, hlk, hrk⟩ := (isBST_T_iff l k' v' r).mp hv
    have hk' : k' = k := h k' (mem_keys_T.mpr (Or.inl rfl))
    have hl : l = E := by
      cases l with
      | E => rfl
      | T _ kl _ _ =>
        have h1 := hlk kl (mem_keys_T.mpr (Or.inl rfl))
        have h2 := h kl (mem_keys_T.mpr (Or.inr (Or.inl (mem_keys_T.mpr (Or.inl rfl)))))
        omega
    have hr : r = E := by
      cases r with
      | E => rfl
      | T _ kr _ _ =>
        have h1 := hrk kr (mem_keys_T.mpr (Or.inl rfl))
        have h2 := h kr (mem_keys_T.mpr (Or.inr (Or.inr (mem_keys_T.mpr (Or.inl rfl)))))
        omega
    exact Or.inr ⟨v', by rw [hl, hr, hk']⟩

/-! ## Bug soundness -/

/-- The failing InsertPost instance: at a key `k2 ≠ k` of the tree, the buggy result has no
binding while the old tree has one. -/
theorem sb_prop_InsertPost_fails {x : Input} (hv : Valid x) {k2 : Nat} (hk2 : k2 ∈ keys x.t)
    (hne : k2 ≠ x.k) : SpecSb_insert_1.prop_InsertPost x.t x.k k2 x.v = some false := by
  obtain ⟨w, hw⟩ := (Sf.find_isSome_iff_mem_keys k2 hv).mpr hk2
  have hne' : ¬ x.k = k2 := fun h => hne h.symm
  simp only [SpecSb_insert_1.prop_InsertPost, implies, show isBST x.t = true from hv, ite_true,
    sb_insert_eq, sb_find_eq, Sf.find, hw, hne', ite_false, eqb]
  by_cases h1 : k2 < x.k
  · simp [h1]
  · by_cases h2 : x.k < k2
    · simp [h1, h2]
    · omega

/-- **BS**: on a BST that holds a key other than `k`, P fails on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  intro ⟨hpost, _⟩
  obtain ⟨k2, hk2, hne⟩ := (member_eq_true_iff x).mp hm
  exact hpost k2 (sb_prop_InsertPost_fails hv hk2 hne)

/-! ## Fix correctness -/

/-- **FC**: P holds on the correct code at every valid input (b is not needed). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x :=
  ⟨fun k2 => by simp [Holds, SpecSf.prop_InsertPost_valid hv],
   by simp [Holds, SpecSf.prop_InsertModel_valid hv]⟩

/-! ## Fix soundness -/

/-- **FS**: on a BST with no key other than `k`, the buggy and the correct insert agree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hm : member x = false) :
    Sb_insert_1.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  rcases eq_E_or_single_of_keys_eq hv ((member_eq_false_iff x).mp hm) with h | ⟨v', h⟩
  · rw [h]; rfl
  · rw [h, sb_insert_eq]; simp [Sf.insert]

/-- The footprint of the fix is exactly b: on every BST where b holds, the outputs differ
(so `¬ member` is an exact footprint, and `member` is exactly where the fix changes the code). -/
theorem fix_changes_output (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_insert_1.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := by
  intro heq
  obtain ⟨k2, hk2, hne⟩ := (member_eq_true_iff x).mp hm
  have hb := sb_prop_InsertPost_fails hv hk2 hne
  have hf := SpecSf.prop_InsertPost_valid hv x.k k2 x.v
  simp only [SpecSb_insert_1.prop_InsertPost, SpecSf.prop_InsertPost, heq, sb_find_eq] at hb hf
  rw [hb] at hf
  simp at hf

end BST.Claims.insert_1
