import EtnaLean.BST.Claims.delete_4.Pred
import EtnaLean.BST.Lib.Sf
/-!
# BST/delete_4: bug soundness, fix correctness, fix soundness

S = `delete x.k x.t`. The mutant's `delete` drops the node on the way down: when the root key
`k'` differs from `k` it returns `delete k l` (or `delete k r`) instead of rebuilding
`T _ k' v' _`. b (`member`): the tree is a node whose root key differs from `k`.

- BS: on b, `DeletePost` fails at `k2 = k'` (the root binding is lost).
- FC: `Pf` holds on every valid input (the library's item-6 theorems).
- FS: off b the tree is `E` or its root key is `k`, where both codes compute `join l r`.
-/

namespace BST.Claims.delete_4
open BST Tree BST.SpecLib Etna

/-! ## The functions the mutant did not change -/

/-- The mutant's `join` is the correct one. -/
theorem Sb_join_eq_Sf_join (l r : Tree) : Sb_delete_4.join l r = Sf.join l r := by
  induction l generalizing r with
  | E => rfl
  | T l1 k v r1 _ ihr =>
    cases r with
    | E => rfl
    | T l2 k2 v2 r2 => simp only [Sb_delete_4.join, Sf.join, ihr]

/-- The mutant's `find` is the correct one. -/
theorem Sb_find_eq_Sf_find (k : Nat) (t : Tree) : Sb_delete_4.find k t = Sf.find k t := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr => simp only [Sb_delete_4.find, Sf.find, ihl, ihr]

/-! ## The mutant's `delete` -/

/-- The buggy `delete` keeps only keys of its input. -/
theorem mem_keys_Sb_delete {x k : Nat} {t : Tree} (h : x ∈ keys (Sb_delete_4.delete k t)) :
    x ∈ keys t := by
  induction t with
  | E => exact h
  | T l k' v r ihl ihr =>
    simp only [Sb_delete_4.delete] at h
    split at h
    · exact mem_keys_T.mpr (Or.inr (Or.inl (ihl h)))
    · split at h
      · exact mem_keys_T.mpr (Or.inr (Or.inr (ihr h)))
      · rw [Sb_join_eq_Sf_join] at h
        exact mem_keys_T.mpr (Or.inr (Sf.mem_keys_join.mp h))

/-- On a BST whose root key `k'` differs from `k`, the buggy `delete k` loses the key `k'`. -/
theorem find_root_Sb_delete {l r : Tree} {k k' v' : Nat} (hv : isBST (T l k' v' r) = true)
    (hne : k ≠ k') : Sf.find k' (Sb_delete_4.delete k (T l k' v' r)) = none := by
  obtain ⟨_, _, hlk, hrk⟩ := (isBST_T_iff l k' v' r).mp hv
  apply Sf.find_eq_none_of_not_mem_keys
  intro hmem
  simp only [Sb_delete_4.delete] at hmem
  by_cases hlt : k < k'
  · simp only [hlt, ite_true] at hmem
    exact Nat.lt_irrefl _ (hlk _ (mem_keys_Sb_delete hmem))
  · have hgt : k' < k := by omega
    simp only [hlt, hgt, ite_true, ite_false] at hmem
    exact Nat.lt_irrefl _ (hrk _ (mem_keys_Sb_delete hmem))

/-! ## Bug soundness -/

/-- On a valid input in b, `DeletePost` on the buggy code fails at the root key. -/
theorem prop_DeletePost_root_fails {l r : Tree} {k k' v' : Nat}
    (hv : isBST (T l k' v' r) = true) (hne : k ≠ k') :
    SpecSb_delete_4.prop_DeletePost (T l k' v' r) k k' = some false := by
  have hfind : Sf.find k' (T l k' v' r) = some v' := by simp [Sf.find]
  simp only [SpecSb_delete_4.prop_DeletePost, implies, hv, ite_true, Sb_find_eq_Sf_find,
    find_root_Sb_delete hv hne, hne, ite_false, hfind]
  rfl

/-- **BS (PROVED).** Every valid input in b violates P on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x := by
  obtain ⟨t, k⟩ := x
  cases t with
  | E => simp [member, rootKeyDiffers] at hb
  | T l k' v' r =>
    have hne : k ≠ k' := by simpa [member, rootKeyDiffers] using hb
    intro hP
    exact hP.1 k' (prop_DeletePost_root_fails hv hne)

/-! ## Fix correctness -/

/-- **FC (PROVED).** The correct code satisfies P on every valid input in b (in fact on every
valid input). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hb : member x = true) : Pf x := by
  refine ⟨fun k2 => ?_, ?_⟩
  · simp [Holds, SpecSf.prop_DeletePost_valid hv]
  · simp [Holds, SpecSf.prop_DeleteModel_valid hv]

/-! ## Fix soundness -/

/-- **FS (PROVED).** Off b the buggy and correct `delete` return the same tree (validity is not
needed). -/
theorem fix_soundness (x : Input) (_hv : Valid x) (hb : member x = false) :
    Sb_delete_4.delete x.k x.t = Sf.delete x.k x.t := by
  obtain ⟨t, k⟩ := x
  cases t with
  | E => rfl
  | T l k' v' r =>
    have hk : k = k' := by simpa [member, rootKeyDiffers] using hb
    subst hk
    simp only [Sb_delete_4.delete, Sf.delete, Nat.lt_irrefl, ite_false, Sb_join_eq_Sf_join]

end BST.Claims.delete_4
