import EtnaLean.BST.Claims.delete_5.Pred
import EtnaLean.BST.Lib.Sf
/-!
# BST/delete_5: bug soundness, fix correctness and fix soundness

Mutant `delete_5` swaps the two comparisons of `delete`: when `k' < k` it descends into the left
subtree, when `k < k'` into the right. In a BST the wrong subtree never contains `k`, so the
buggy `delete` returns its input unchanged unless `k` is the root key (then `join l r` runs, as
in the correct code).

- `delete_eq_self_of_not_mem_keys` (both codes, no invariant): deleting an absent key is the
  identity.
- `Sb_delete_eq_self_of_ne_root`: on a BST whose root key is not `k`, the buggy `delete` is the
  identity (the descent goes into the subtree that cannot hold `k`).
- `join_eq_Sf_join`: the buggy and correct `join` coincide (the mutant does not touch it).
-/

namespace BST.Claims.delete_5
open BST Tree BST.SpecLib Etna

/-! ## `delete` on an absent key -/

/-- The buggy `delete` of a key that is not in the tree returns the tree. -/
theorem Sb_delete_eq_self_of_not_mem_keys {k : Nat} {t : Tree} (h : k ∉ keys t) :
    Sb_delete_5.delete k t = t := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    rw [mem_keys_T] at h
    simp only [Sb_delete_5.delete]
    split
    · rw [ihl (fun hk => h (Or.inr (Or.inl hk)))]
    · split
      · rw [ihr (fun hk => h (Or.inr (Or.inr hk)))]
      · exact absurd (by omega) (fun hk => h (Or.inl hk))

/-- The correct `delete` of a key that is not in the tree returns the tree. -/
theorem Sf_delete_eq_self_of_not_mem_keys {k : Nat} {t : Tree} (h : k ∉ keys t) :
    Sf.delete k t = t := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    rw [mem_keys_T] at h
    simp only [Sf.delete]
    split
    · rw [ihl (fun hk => h (Or.inr (Or.inl hk)))]
    · split
      · rw [ihr (fun hk => h (Or.inr (Or.inr hk)))]
      · exact absurd (by omega) (fun hk => h (Or.inl hk))

/-! ## The buggy `delete` below the root -/

/-- On a BST whose root key is not `k`, the buggy `delete` returns the tree: when `k' < k` it
descends into `l` and when `k < k'` into `r`, and the BST invariant keeps `k` out of that
subtree. -/
theorem Sb_delete_eq_self_of_ne_root {l r : Tree} {k k' v : Nat}
    (ht : isBST (T l k' v r) = true) (hne : k ≠ k') :
    Sb_delete_5.delete k (T l k' v r) = T l k' v r := by
  obtain ⟨_, _, hlk, hrk⟩ := (isBST_T_iff l k' v r).mp ht
  simp only [Sb_delete_5.delete]
  by_cases hgt : k' < k
  · have hl : k ∉ keys l := fun hk => by have := hlk k hk; omega
    simp [hgt, Sb_delete_eq_self_of_not_mem_keys hl]
  · have hlt : k < k' := by omega
    have hr : k ∉ keys r := fun hk => by have := hrk k hk; omega
    simp [hgt, hlt, Sb_delete_eq_self_of_not_mem_keys hr]

/-! ## `join` is untouched by the mutant -/

theorem join_eq_Sf_join : (l r : Tree) → Sb_delete_5.join l r = Sf.join l r
  | E, _ => by simp [Sb_delete_5.join, Sf.join]
  | T _ _ _ _, E => by simp [Sb_delete_5.join, Sf.join]
  | T _ _ _ r, T l' _ _ _ => by
    simp only [Sb_delete_5.join, Sf.join, join_eq_Sf_join r l']

/-! ## Bug soundness -/

/-- The buggy output's bindings differ from the model `deleteKey k (toList t)` whenever `k` is a
key of `t` and the buggy `delete` returned `t`. -/
theorem toList_ne_deleteKey_of_mem_keys {k : Nat} {t : Tree} (hk : k ∈ keys t) :
    toList t ≠ deleteKey k (toList t) := by
  obtain ⟨v, hv⟩ := (mem_keys_iff_exists_mem_toList k t).mp hk
  intro heq
  have := (mem_deleteKey.mp (heq ▸ hv)).2
  exact this rfl

/-- **BS (PROVED).** On a valid input where the key lies strictly below the root, the buggy
code fails P: it returns the tree unchanged, so `DeleteModel` fails. -/
theorem bug_sound (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x := by
  rcases x with ⟨t, k⟩
  cases t with
  | E => simp [member, presentBelowRoot] at hb
  | T l k' v r =>
    have hbelow : k ≠ k' ∧ (k ∈ keys l ∨ k ∈ keys r) := by
      simpa [member, presentBelowRoot] using hb
    have hvt : isBST (T l k' v r) = true := hv
    have hkt : k ∈ keys (T l k' v r) := mem_keys_T.mpr (Or.inr hbelow.2)
    intro ⟨_, hmodel⟩
    apply hmodel
    simp only [SpecSb_delete_5.prop_DeleteModel, implies, hvt, ite_true,
      Sb_delete_eq_self_of_ne_root hvt hbelow.1]
    simp [eqb, toList_ne_deleteKey_of_mem_keys hkt]

/-! ## Fix correctness -/

/-- **FC (PROVED).** The correct code satisfies P on every valid input (in particular where b
holds), by the library's item-6 theorems. -/
theorem fix_correct (x : Input) (hv : Valid x) (_hb : member x = true) : Pf x := by
  refine ⟨fun k2 => ?_, ?_⟩
  · simp [Holds, SpecSf.prop_DeletePost_valid hv]
  · simp [Holds, SpecSf.prop_DeleteModel_valid hv]

/-! ## Fix soundness -/

/-- **FS (PROVED).** Outside b the fix changes nothing: on a valid input whose key is absent or
is the root key, the buggy and the correct `delete` return the same tree. (Validity is not
needed: an absent key leaves both trees unchanged, and a root key runs the same `join`.) -/
theorem fix_sound (x : Input) (_hv : Valid x) (hb : member x = false) :
    Sb_delete_5.delete x.k x.t = Sf.delete x.k x.t := by
  rcases x with ⟨t, k⟩
  cases t with
  | E => rfl
  | T l k' v r =>
    by_cases hroot : k = k'
    · subst hroot
      simp [Sb_delete_5.delete, Sf.delete, join_eq_Sf_join]
    · have hsub : ¬ (k ∈ keys l ∨ k ∈ keys r) := by
        simpa [member, presentBelowRoot, hroot] using hb
      have hnot : k ∉ keys (T l k' v r) := by
        rw [mem_keys_T]
        rintro (h | h)
        · exact hroot h
        · exact hsub h
      rw [Sb_delete_eq_self_of_not_mem_keys hnot, Sf_delete_eq_self_of_not_mem_keys hnot]

/-- On b the fix changes the output (the buggy one keeps `k`, the correct one drops it), so with
`fix_sound` the fix's exact footprint on valid inputs is b. -/
theorem fix_changes_on_member (x : Input) (hv : Valid x) (hb : member x = true) :
    Sb_delete_5.delete x.k x.t ≠ Sf.delete x.k x.t := by
  rcases x with ⟨t, k⟩
  cases t with
  | E => simp [member, presentBelowRoot] at hb
  | T l k' v r =>
    have hbelow : k ≠ k' ∧ (k ∈ keys l ∨ k ∈ keys r) := by
      simpa [member, presentBelowRoot] using hb
    have hvt : isBST (T l k' v r) = true := hv
    have hkt : k ∈ keys (T l k' v r) := mem_keys_T.mpr (Or.inr hbelow.2)
    intro heq
    simp only [Sb_delete_eq_self_of_ne_root hvt hbelow.1] at heq
    apply toList_ne_deleteKey_of_mem_keys hkt
    rw [← Sf.toList_delete k hvt, ← heq]

/-! ## b is not vacuous -/

/-- A valid input in b: delete the left child's key from a two-node tree. -/
example : Valid ⟨T (T E 0 0 E) 1 0 E, 0⟩ ∧ member ⟨T (T E 0 0 E) 1 0 E, 0⟩ = true :=
  ⟨by unfold Valid; decide, by decide⟩

end BST.Claims.delete_5
