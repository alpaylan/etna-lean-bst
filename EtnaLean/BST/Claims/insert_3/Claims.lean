import EtnaLean.BST.Claims.insert_3.Pred
import EtnaLean.BST.Lib.Sf
/-!
# BST/insert_3: bug soundness, fix correctness and fix soundness

Mutant `insert_3`: when `insert` reaches the node whose key equals `k`, it returns the node
unchanged (`T l k' v' r`) instead of rebinding it to `v` (`T l k' v r`).

The blind predicate b = `member` says some node of `t` has key `k` and a value other than `v`.
`boundToOther` searches every node, while `find` descends, so bug soundness uses the BST
invariant to bridge the two (`find_eq_some_of_boundToOther`). Fix soundness needs no invariant:
off b, every node with key `k` already holds `v`, so the buggy and the fixed node coincide.
-/

namespace BST.Claims.insert_3
open BST Tree BST.SpecLib Etna

/-! ## The buggy and the fixed `find` are the same function -/

theorem Sb_find_eq_Sf_find (k : Nat) (t : Tree) : Sb_insert_3.find k t = Sf.find k t := by
  induction t with
  | E => rfl
  | T l k' v' r ihl ihr => simp only [Sb_insert_3.find, Sf.find, ihl, ihr]

/-! ## The blind predicate against the tree -/

theorem mem_keys_of_boundToOther {k v : Nat} {t : Tree} (h : boundToOther k v t = true) :
    k ∈ keys t := by
  induction t with
  | E => simp [boundToOther] at h
  | T l k' v' r ihl ihr =>
    rw [mem_keys_T]
    simp only [boundToOther, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨hk, _⟩ | hl) | hr
    · exact Or.inl hk.symm
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

/-- On a BST, b means `find k t` returns a value other than `v`. -/
theorem find_eq_some_of_boundToOther {k v : Nat} {t : Tree} (hbst : isBST t = true)
    (h : boundToOther k v t = true) : ∃ w, Sf.find k t = some w ∧ w ≠ v := by
  induction t with
  | E => simp [boundToOther] at h
  | T l k' v' r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l k' v' r).mp hbst
    simp only [boundToOther, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨hk, hv⟩ | hbl) | hbr
    · exact ⟨v', by simp [Sf.find, hk], hv⟩
    · have hlt : k < k' := hlk k (mem_keys_of_boundToOther hbl)
      simpa [Sf.find, hlt] using ihl hl hbl
    · have hgt : k' < k := hrk k (mem_keys_of_boundToOther hbr)
      simpa [Sf.find, Nat.not_lt.mpr (Nat.le_of_lt hgt), hgt] using ihr hr hbr

/-! ## The buggy insert at the inserted key -/

/-- The buggy insert keeps an existing binding of `k`, and adds `v` only when `k` is absent. -/
theorem find_Sb_insert_self (k v : Nat) (t : Tree) :
    Sf.find k (Sb_insert_3.insert k v t) = (Sf.find k t).or (some v) := by
  induction t with
  | E => simp [Sb_insert_3.insert, Sf.find]
  | T l k' v' r ihl ihr =>
    simp only [Sb_insert_3.insert]
    by_cases hlt : k < k'
    · simp [hlt, Sf.find, ihl]
    · by_cases hgt : k' < k
      · simp [hlt, hgt, Sf.find, ihr]
      · simp [hlt, hgt, Sf.find]

/-! ## Bug soundness -/

/-- On b, InsertPost fails on the buggy code at `k2 = k`. -/
theorem prop_InsertPost_self_fails {x : Input} (hv : Valid x) (hm : member x = true) :
    SpecSb_insert_3.prop_InsertPost x.t x.k x.k x.v = some false := by
  have hbst : isBST x.t = true := hv
  obtain ⟨w, hw, hne⟩ := find_eq_some_of_boundToOther hbst hm
  simp [SpecSb_insert_3.prop_InsertPost, implies, hbst, Sb_find_eq_Sf_find,
    find_Sb_insert_self, hw, eqb, hne]

/-- **Bug soundness (PROVED).** Every valid input in b violates P on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x :=
  fun hP => hP.1 x.k (prop_InsertPost_self_fails hv hm)

/-! ## Fix correctness -/

/-- **Fix correctness (PROVED).** The correct code satisfies P on every valid input in b (in
fact on every valid input). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x := by
  refine ⟨fun k2 => ?_, ?_⟩
  · simp [Holds, SpecSf.prop_InsertPost_valid hv x.k k2 x.v]
  · simp [Holds, SpecSf.prop_InsertModel_valid hv x.k x.v]

/-! ## Fix soundness -/

/-- Off b, the buggy and the fixed insert give the same tree, on any tree. -/
theorem Sb_insert_eq_Sf_insert {k v : Nat} {t : Tree} (h : boundToOther k v t = false) :
    Sb_insert_3.insert k v t = Sf.insert k v t := by
  induction t with
  | E => rfl
  | T l k' v' r ihl ihr =>
    simp only [boundToOther, Bool.or_eq_false_iff, Bool.and_eq_false_imp,
      decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not] at h
    obtain ⟨⟨hnode, hl⟩, hr⟩ := h
    simp only [Sb_insert_3.insert, Sf.insert, ihl hl, ihr hr]
    by_cases hlt : k < k'
    · simp [hlt]
    · by_cases hgt : k' < k
      · simp [hlt, hgt]
      · simp [hlt, hgt, hnode (by omega)]

/-- **Fix soundness (PROVED).** On every valid input outside b, the fix changes nothing: the
buggy and the fixed insert return the same tree. (Validity is not needed.) -/
theorem fix_soundness (x : Input) (_hv : Valid x) (hm : member x = false) :
    Sb_insert_3.insert x.k x.v x.t = Sf.insert x.k x.v x.t :=
  Sb_insert_eq_Sf_insert hm

end BST.Claims.insert_3
