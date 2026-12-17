import EtnaLean.BST.Claims.insert_2.Pred
import EtnaLean.BST.Lib.Sf
/-!
# BST/insert_2: bug soundness, fix correctness and fix soundness

The mutant drops the right descent of `insert`: for `k ≥ k'` it returns `T l k' v r`, so it
descends only left and, at the first left-spine node with key `m ≤ k` (`spineFloor`), overwrites
that node's value with `v`. When `m = k` (or no such node exists) this is the correct result.
When `m < k` the output is `t` with `m` rebound to `v`, while `Sf` inserts `k` in the right
subtree. The two agree exactly when `m` already maps to `v` and `t` already maps `k` to `v`
(`masked`), which is `¬ member`.

* BS `bug_soundness`: on a valid member, `InsertPost` fails at `k2 = m` (`w ≠ v`) or at `k2 = k`.
* FC `fix_correctness`: from the `Sf` library.
* FS `fix_soundness`: on a valid non-member the buggy and correct outputs are equal.
* `footprint_exact`: on a valid member they differ, so `¬ member` is the exact footprint.
-/

namespace BST.Claims.insert_2
open BST Tree BST.SpecLib Etna

/-! ## The left spine -/

theorem spineFloor_E (k : Nat) : spineFloor k E = none := rfl

/-- `spineFloor` stops at the root when its key is `≤ k`, else continues in the left subtree. -/
theorem spineFloor_T (k : Nat) (l : Tree) (k' v' : Nat) (r : Tree) :
    spineFloor k (T l k' v' r) = if k' ≤ k then some (k', v') else spineFloor k l := by
  by_cases h : k' ≤ k <;> simp [spineFloor, leftSpine, h]

/-- The floor binding is at a key `≤ k`, and `t` maps that key to that value (no invariant
needed: `find` follows the same left descent). -/
theorem find_of_spineFloor {k m w : Nat} {t : Tree} (hf : spineFloor k t = some (m, w)) :
    m ≤ k ∧ Sf.find m t = some w := by
  induction t with
  | E => simp [spineFloor_E] at hf
  | T l k' v' r ihl _ =>
    rw [spineFloor_T] at hf
    split at hf
    · simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨by assumption, by simp [Sf.find]⟩
    · obtain ⟨hmk, hfind⟩ := ihl hf
      exact ⟨hmk, by simp [Sf.find, show m < k' by omega, hfind]⟩

/-! ## The buggy code -/

/-- The mutant changes only `insert`: its `find` is the correct one. -/
theorem sb_find_eq_sf_find (k : Nat) (t : Tree) : Sb_insert_2.find k t = Sf.find k t := by
  induction t with
  | E => rfl
  | T l k' v' r ihl ihr => simp only [Sb_insert_2.find, Sf.find, ihl, ihr]

/-- When the left descent stops at a key `m < k`, the buggy insert rebinds `m` to `v` and changes
no other lookup (no invariant needed). -/
theorem find_sb_insert_of_spineFloor_lt {k v m w : Nat} {t : Tree}
    (hf : spineFloor k t = some (m, w)) (hm : m < k) (k2 : Nat) :
    Sf.find k2 (Sb_insert_2.insert k v t) = if k2 = m then some v else Sf.find k2 t := by
  induction t with
  | E => simp [spineFloor_E] at hf
  | T l k' v' r ihl _ =>
    rw [spineFloor_T] at hf
    split at hf
    · -- The descent stops at the root: `m = k'`, whose value becomes `v`.
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp only [Sb_insert_2.insert, show ¬ k < k' by omega, ↓reduceIte, Sf.find]
      by_cases h1 : k2 < k'
      · simp [h1, Nat.ne_of_lt h1]
      · by_cases h2 : k' < k2
        · simp [h1, h2, Nat.ne_of_gt h2]
        · simp [show k2 = k' by omega]
    · -- The descent goes left: `m ≤ k < k'`.
      have hk : k < k' := by omega
      simp only [Sb_insert_2.insert, hk, ite_true, Sf.find, ihl hf]
      by_cases h1 : k2 < k'
      · simp [h1]
      · simp [h1, show k2 ≠ m by omega]

/-- The correct insert leaves a tree unchanged when the key already maps to the value. -/
theorem sf_insert_of_find {k v : Nat} {t : Tree} (h : Sf.find k t = some v) :
    Sf.insert k v t = t := by
  induction t with
  | E => simp [Sf.find] at h
  | T l k' v' r ihl ihr =>
    by_cases h1 : k < k'
    · simp only [Sf.find, h1, ite_true] at h
      simp [Sf.insert, h1, ihl h]
    · by_cases h2 : k' < k
      · simp only [Sf.find, h1, h2, ite_true, ite_false] at h
        simp [Sf.insert, h1, h2, ihr h]
      · simp only [Sf.find, h1, h2, ite_false, Option.some.injEq] at h
        simp [Sf.insert, h1, h2, h]

/-- The buggy and correct inserts agree whenever every floor `m < k` is masked: `m` already
maps to `v` and `t` already maps `k` to `v` (no invariant needed). -/
theorem sb_insert_eq_sf_insert {k v : Nat} {t : Tree}
    (h : ∀ m w, spineFloor k t = some (m, w) → m < k → w = v ∧ Sf.find k t = some v) :
    Sb_insert_2.insert k v t = Sf.insert k v t := by
  induction t with
  | E => rfl
  | T l k' v' r ihl _ =>
    by_cases hlt : k < k'
    · have hl : ∀ m w, spineFloor k l = some (m, w) → m < k → w = v ∧ Sf.find k l = some v := by
        intro m w hf hm
        have := h m w (by rw [spineFloor_T]; simp [show ¬ k' ≤ k by omega, hf]) hm
        simpa [Sf.find, hlt] using this
      simp [Sb_insert_2.insert, Sf.insert, hlt, ihl hl]
    · by_cases hgt : k' < k
      · -- The floor is the root `k' < k`: masked means `v' = v` and `r` already maps `k` to `v`.
        obtain ⟨rfl, hfind⟩ := h k' v' (by rw [spineFloor_T]; simp [show k' ≤ k by omega]) hgt
        simp only [Sf.find, hlt, hgt, ite_true, ite_false] at hfind
        simp [Sb_insert_2.insert, Sf.insert, hlt, hgt, sf_insert_of_find hfind]
      · have hk : k' = k := by omega
        subst hk
        simp [Sb_insert_2.insert, Sf.insert]

/-! ## The blind predicate, unfolded -/

theorem member_eq_true_iff (x : Input) :
    member x = true ↔ ∃ m w, spineFloor x.k x.t = some (m, w) ∧ m < x.k ∧
      ¬ (w = x.v ∧ L_find x.k (toList x.t) = some x.v) := by
  unfold member masked
  cases spineFloor x.k x.t with
  | none => simp
  | some p =>
    obtain ⟨m, w⟩ := p
    constructor
    · intro h
      refine ⟨m, w, rfl, ?_⟩
      by_cases h2 : w = x.v <;> by_cases h3 : L_find x.k (toList x.t) = some x.v <;> simp_all
    · rintro ⟨m', w', he, hm, hn⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      by_cases h2 : w = x.v <;> by_cases h3 : L_find x.k (toList x.t) = some x.v <;> simp_all

theorem member_eq_false_iff (x : Input) :
    member x = false ↔ ∀ m w, spineFloor x.k x.t = some (m, w) → m < x.k →
      w = x.v ∧ L_find x.k (toList x.t) = some x.v := by
  rw [← Bool.not_eq_true, member_eq_true_iff]
  constructor
  · intro h m w hf hm
    exact Classical.byContradiction fun hn => h ⟨m, w, hf, hm, hn⟩
  · rintro h ⟨m, w, hf, hm, hn⟩
    exact hn (h m w hf hm)

/-! ## The properties, unfolded on valid inputs -/

/-- `InsertPost` on the buggy code at a BST is a decided lookup equation. -/
theorem sb_prop_InsertPost_eq {t : Tree} (h : isBST t = true) (k k2 v : Nat) :
    SpecSb_insert_2.prop_InsertPost t k k2 v =
      some (decide (Sf.find k2 (Sb_insert_2.insert k v t) =
        if k = k2 then some v else Sf.find k2 t)) := by
  simp only [SpecSb_insert_2.prop_InsertPost, implies, h, ite_true, eqb, sb_find_eq_sf_find]

/-- `InsertPost` holds on the buggy code at a BST only if its lookup equation holds. -/
theorem sb_insertPost_eq_of_holds {t : Tree} (h : isBST t = true) {k k2 v : Nat}
    (hp : Holds (SpecSb_insert_2.prop_InsertPost t k k2 v)) :
    Sf.find k2 (Sb_insert_2.insert k v t) = if k = k2 then some v else Sf.find k2 t := by
  rw [sb_prop_InsertPost_eq h] at hp
  simpa [Holds] using hp

/-! ## The claims -/

/-- **Bug soundness (PROVED).** On a valid input in b, the buggy insert fails P: `InsertPost`
fails at the floor key `m` when its value changes (`w ≠ v`), else at `k`, which is not bound
to `v`. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x := by
  rintro ⟨hpost, _⟩
  obtain ⟨m, w, hf, hm, hn⟩ := (member_eq_true_iff x).mp hb
  have hfind := find_sb_insert_of_spineFloor_lt (v := x.v) hf hm
  by_cases hw : w = x.v
  · -- `m` keeps its value, so `k` is not bound to `v`: `InsertPost` fails at `k2 = k`.
    have hk := sb_insertPost_eq_of_holds hv (hpost x.k)
    simp only [hfind, Nat.ne_of_gt hm, ↓reduceIte, Sf.find_eq_L_find x.k hv] at hk
    exact hn ⟨hw, hk⟩
  · -- `m` is rebound from `w` to `v`: `InsertPost` fails at `k2 = m`.
    have hk := sb_insertPost_eq_of_holds hv (hpost m)
    simp only [hfind, Nat.ne_of_gt hm, ↓reduceIte, (find_of_spineFloor hf).2] at hk
    exact hw (Option.some.inj hk).symm

/-- **Fix correctness (PROVED).** On a valid input in b, the correct insert satisfies P
(it does on every valid input). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hb : member x = true) : Pf x :=
  ⟨fun k2 => by simp [Holds, SpecSf.prop_InsertPost_valid hv x.k k2 x.v],
    by simp [Holds, SpecSf.prop_InsertModel_valid hv x.k x.v]⟩

/-- **Fix soundness (PROVED).** On a valid input outside b, the buggy and correct inserts return
the same tree. -/
theorem fix_soundness (x : Input) (hv : Valid x) (hb : member x = false) :
    Sb_insert_2.insert x.k x.v x.t = Sf.insert x.k x.v x.t := by
  apply sb_insert_eq_sf_insert
  intro m w hf hm
  rw [Sf.find_eq_L_find x.k hv]
  exact (member_eq_false_iff x).mp hb m w hf hm

/-- Equal outputs give equal properties: P reads the buggy code only through `insert` and
`find`, and `find` is the correct one. -/
theorem P_of_Pf_of_insert_eq (x : Input)
    (heq : Sb_insert_2.insert x.k x.v x.t = Sf.insert x.k x.v x.t) (hf : Pf x) : P x := by
  obtain ⟨hpost, hmodel⟩ := hf
  refine ⟨fun k2 => ?_, ?_⟩
  · have := hpost k2
    simpa only [SpecSb_insert_2.prop_InsertPost, SpecSf.prop_InsertPost, heq,
      sb_find_eq_sf_find] using this
  · simpa only [SpecSb_insert_2.prop_InsertModel, SpecSf.prop_InsertModel, heq] using hmodel

/-- **Exact footprint.** On a valid input in b, the buggy and correct inserts differ. With
`fix_soundness`, `¬ member` is exactly the set of valid inputs on which the fix changes
nothing. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hb : member x = true) :
    Sb_insert_2.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t := fun heq =>
  bug_soundness x hv hb (P_of_Pf_of_insert_eq x heq (fix_correctness x hv hb))

end BST.Claims.insert_2
