import EtnaLean.BST.Claims.union_8.Win
import EtnaLean.BST.Lib.Sf
/-!
# BST/union_8: the three claims

S = `union x.t1 x.t2`; Sb = `Sb_union_8.union` (the `k > k'` arm swaps the arguments instead of
splitting `t2`), Sf = `Sf.union`. b = `member` (`Pred.lean`).

* **BS** (`bug_soundness`): PROVED, for every valid input (no fuel bound).
* **FC** (`fix_correctness`): RESTRICTED to `Sf.size x.t1 < fuel`, the bound under which the
  library proves Sf's union correct. Without it FC is REFUTED
  (`fix_correctness_refuted_without_fuel`: a left spine of height `fuel + 1`).
* **FS** (`fix_soundness_refuted`): REFUTED by a swap with no shared key.
* **FS quantified** by the exact footprint `noSwap` (`footprint_sound`, `footprint_exact`, under
  `Sf.size x.t1 < fuel`): Sb and Sf agree exactly when the buggy recursion never reaches its swap
  arm. `b ⊆ ¬noSwap` (`noSwap_false_of_member`), and `¬noSwap ⊄ b` (`fsWitness`, `missWitness`).

The core of BS is `find_union_eq_win`: along a key `k` of both trees, Sb's union keeps the value
of the tree chosen by the path merge `win` (`Win.lean`), or loses `k` when the fuel runs out.
-/

namespace BST.Claims.union_8
open BST Tree BST.SpecLib Etna

/-! ## The buggy file's helpers are the correct ones -/

theorem Sb_below_eq (c : Nat) (t : Tree) : Sb_union_8.below c t = Sf.below c t := by
  induction t with
  | E => rfl
  | T l x v r ihl ihr => simp only [Sb_union_8.below, Sf.below, ihl, ihr]

theorem Sb_above_eq (c : Nat) (t : Tree) : Sb_union_8.above c t = Sf.above c t := by
  induction t with
  | E => rfl
  | T l x v r ihl ihr => simp only [Sb_union_8.above, Sf.above, ihl, ihr]

theorem Sb_find_eq (k : Nat) (t : Tree) : Sb_union_8.find k t = Sf.find k t := by
  induction t with
  | E => rfl
  | T l x v r ihl ihr => simp only [Sb_union_8.find, Sf.find, ihl, ihr]

theorem find_T (k : Nat) (l : Tree) (x v : Nat) (r : Tree) :
    Sf.find k (T l x v r) = if k < x then Sf.find k l else if x < k then Sf.find k r else some v :=
  rfl

/-- One step of the buggy union on two nodes. -/
theorem Sb_union_succ_T_T (l1 : Tree) (x v1 : Nat) (r1 l2 : Tree) (y v2 : Nat) (r2 : Tree)
    (f : Nat) :
    Sb_union_8.union_ (T l1 x v1 r1) (T l2 y v2 r2) (f + 1) =
      if x = y then T (Sb_union_8.union_ l1 l2 f) x v1 (Sb_union_8.union_ r1 r2 f)
      else if x < y then
        T (Sb_union_8.union_ l1 (Sf.below x l2) f) x v1
          (Sb_union_8.union_ r1 (T (Sf.above x l2) y v2 r2) f)
      else Sb_union_8.union_ (T l2 y v2 r2) (T l1 x v1 r1) f := by
  simp only [Sb_union_8.union_, Sb_below_eq, Sb_above_eq]

/-! ## Search paths -/

theorem pathTo_T (k : Nat) (l : Tree) (x v : Nat) (r : Tree) :
    pathTo k (T l x v r) = if k < x then x :: pathTo k l else if x < k then x :: pathTo k r else [] :=
  rfl

theorem mem_keys_of_mem_pathTo {k z : Nat} {t : Tree} (h : z ∈ pathTo k t) : z ∈ keys t := by
  induction t with
  | E => simp [pathTo] at h
  | T l x v r ihl ihr =>
    rw [pathTo_T] at h
    rw [mem_keys_T]
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (ihl h))
    · split at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (ihr h))
      · simp at h

theorem ne_of_mem_pathTo {k z : Nat} {t : Tree} (h : z ∈ pathTo k t) : z ≠ k := by
  induction t with
  | E => simp [pathTo] at h
  | T l x v r ihl ihr =>
    rw [pathTo_T] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · exact ihl h
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · omega
        · exact ihr h
      · simp at h

/-- The search path of a BST: a later key lies on `k`'s side of an earlier one. -/
theorem pathTo_pairwise (k : Nat) {t : Tree} (ht : isBST t = true) :
    (pathTo k t).Pairwise (SearchOrder k) := by
  induction t with
  | E => simp [pathTo]
  | T l x v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff l x v r).mp ht
    rw [pathTo_T]
    split
    · refine List.pairwise_cons.mpr ⟨fun z hz => ⟨fun _ => hlk z (mem_keys_of_mem_pathTo hz),
        fun h => by omega⟩, ihl hl⟩
    · split
      · refine List.pairwise_cons.mpr ⟨fun z hz => ⟨fun h => by omega,
          fun _ => hrk z (mem_keys_of_mem_pathTo hz)⟩, ihr hr⟩
      · exact List.Pairwise.nil

theorem head_pathTo_T {k z : Nat} {l : Tree} {x v : Nat} {r : Tree}
    (h : (pathTo k (T l x v r)).head? = some z) : z = x := by
  rw [pathTo_T] at h
  split at h
  · simp at h; omega
  · split at h
    · simp at h; omega
    · simp at h

/-- Restricting below `c > k` filters `k`'s search path to the keys below `c`. -/
theorem pathTo_below {k c : Nat} {t : Tree} (ht : isBST t = true) (hk : k < c) :
    pathTo k (Sf.below c t) = (pathTo k t).filter fun z => decide (z < c) := by
  induction t with
  | E => rfl
  | T l x v r ihl ihr =>
    obtain ⟨hl, hr, hlk, _⟩ := (isBST_T_iff l x v r).mp ht
    simp only [Sf.below]
    by_cases hcx : c ≤ x
    · rw [ite_eq_left hcx, ihl hl, pathTo_T, ite_eq_left (by omega)]
      simp [show ¬ x < c by omega]
    · rw [ite_eq_right hcx, pathTo_T, pathTo_T]
      by_cases hkx : k < x
      · have hself : ((pathTo k l).filter fun z => decide (z < c)) = pathTo k l :=
          List.filter_eq_self.mpr (fun z hz => by
            have := hlk z (mem_keys_of_mem_pathTo hz); simp; omega)
        simp [hkx, show x < c by omega, hself]
      · by_cases hxk : x < k
        · simp [hkx, hxk, show x < c by omega, ihr hr]
        · simp [hkx, hxk]

/-- Restricting above `c < k` filters `k`'s search path to the keys above `c`. -/
theorem pathTo_above {k c : Nat} {t : Tree} (ht : isBST t = true) (hk : c < k) :
    pathTo k (Sf.above c t) = (pathTo k t).filter fun z => decide (c < z) := by
  induction t with
  | E => rfl
  | T l x v r ihl ihr =>
    obtain ⟨hl, hr, _, hrk⟩ := (isBST_T_iff l x v r).mp ht
    simp only [Sf.above]
    by_cases hxc : x ≤ c
    · rw [ite_eq_left hxc, ihr hr, pathTo_T, ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [show ¬ c < x by omega]
    · rw [ite_eq_right hxc, pathTo_T, pathTo_T]
      by_cases hkx : k < x
      · simp [hkx, show c < x by omega, ihl hl]
      · by_cases hxk : x < k
        · have hself : ((pathTo k r).filter fun z => decide (c < z)) = pathTo k r :=
            List.filter_eq_self.mpr (fun z hz => by
              have := hrk z (mem_keys_of_mem_pathTo hz); simp; omega)
          simp [hkx, hxk, show c < x by omega, hself]
        · simp [hkx, hxk]

/-! ## Two steps of `win` used by the tree recursion -/

/-- The first tree emits its root `x < k`, below every key of the second path. -/
theorem win_cons_of_lt {k x : Nat} {P Q : List Nat} (hxk : x < k)
    (hQ : ∀ y, Q.head? = some y → x < y) :
    win k (x :: P) Q = win k P (Q.filter fun z => decide (x < z)) := by
  cases Q with
  | nil => rw [win, ite_eq_left hxk]; rfl
  | cons y Q =>
    have hxy := hQ y rfl
    rw [win, ite_eq_right (by omega), ite_eq_left hxy, ite_eq_right (by omega)]

/-- The swap arm: the second tree's root `y < k` is below the first tree's root. -/
theorem win_swap_of_lt {k y : Nat} {P Q : List Nat} (hyk : y < k)
    (hP : ∀ x, P.head? = some x → y < x) :
    win k P (y :: Q) = !(win k Q (P.filter fun z => decide (y < z))) := by
  cases P with
  | nil => rw [win, ite_eq_left hyk]; rfl
  | cons x P =>
    have hyx := hP x rfl
    rw [win, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## The buggy union along one key -/

/-- For a key `k` of both BSTs, the buggy union either loses `k` (fuel exhausted) or keeps the
value of the tree that wins the path merge `win`: the second tree's if `win` is `true`. -/
theorem find_union_eq_win (k : Nat) : ∀ (f : Nat) (a b : Tree) (va vb : Nat),
    isBST a = true → isBST b = true → Sf.find k a = some va → Sf.find k b = some vb →
    Sf.find k (Sb_union_8.union_ a b f) = none ∨
      Sf.find k (Sb_union_8.union_ a b f) =
        some (if win k (pathTo k a) (pathTo k b) then vb else va) := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
  intro a b va vb ha hb hfa hfb
  cases a with
  | E => simp [Sf.find] at hfa
  | T l1 x v1 r1 =>
  cases b with
  | E => simp [Sf.find] at hfb
  | T l2 y v2 r2 =>
  obtain ⟨hl1, hr1, _, _⟩ := (isBST_T_iff l1 x v1 r1).mp ha
  obtain ⟨hl2, hr2, _, _⟩ := (isBST_T_iff l2 y v2 r2).mp hb
  cases f with
  | zero => exact Or.inl rfl
  | succ f =>
  have ihf := ih f (Nat.lt_succ_self f)
  rw [Sb_union_succ_T_T]
  by_cases hxy : x = y
  · -- Equal roots: both trees descend to the same side, the first stays first.
    subst hxy
    rw [ite_eq_left rfl]
    rcases Nat.lt_trichotomy k x with hkx | rfl | hxk
    · rw [find_T, ite_eq_left hkx] at hfa hfb ⊢
      rw [pathTo_T, pathTo_T, ite_eq_left hkx, ite_eq_left hkx, win_cons_cons_self]
      exact ihf l1 l2 va vb hl1 hl2 hfa hfb
    · rw [find_T] at hfa
      simp at hfa
      subst hfa
      right; simp [find_T, pathTo_T, win]
    · have hnk : ¬ k < x := by omega
      rw [find_T, ite_eq_right hnk, ite_eq_left hxk] at hfa hfb
      rw [find_T, ite_eq_right hnk, ite_eq_left hxk]
      rw [pathTo_T, pathTo_T, ite_eq_right hnk, ite_eq_left hxk, ite_eq_right hnk, ite_eq_left hxk,
        win_cons_cons_self]
      exact ihf r1 r2 va vb hr1 hr2 hfa hfb
  rw [ite_eq_right hxy]
  by_cases hlt : x < y
  · -- The first root is smaller: it is emitted, the second tree is restricted around it.
    rw [ite_eq_left hlt]
    rcases Nat.lt_trichotomy k x with hkx | rfl | hxk
    · have hbelow : Sf.below x (T l2 y v2 r2) = Sf.below x l2 := by
        simp [Sf.below, Nat.le_of_lt hlt]
      have hfa' : Sf.find k l1 = some va := by rw [find_T, ite_eq_left hkx] at hfa; exact hfa
      have hfb' : Sf.find k (Sf.below x (T l2 y v2 r2)) = some vb := by
        rw [Sf.find_below, ite_eq_left hkx]; exact hfb
      have hwin : win k (pathTo k (T l1 x v1 r1)) (pathTo k (T l2 y v2 r2)) =
          win k (pathTo k l1) (pathTo k (Sf.below x (T l2 y v2 r2))) := by
        rw [pathTo_below hb hkx, pathTo_T k l1, pathTo_T k l2, ite_eq_left hkx, ite_eq_left (by omega),
          win, ite_eq_right hxy, ite_eq_left hlt, ite_eq_left hkx]
      rw [find_T, ite_eq_left hkx, ← hbelow, hwin]
      exact ihf l1 _ va vb hl1 (Sf.isBST_below x hb) hfa' hfb'
    · rw [find_T] at hfa
      simp at hfa
      subst hfa
      right
      rw [find_T, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), pathTo_T k l1,
        ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), pathTo_T, ite_eq_left hlt]
      simp [win, show ¬ y < k by omega]
    · have habove : Sf.above x (T l2 y v2 r2) = T (Sf.above x l2) y v2 r2 := by
        simp [Sf.above, show ¬ y ≤ x by omega]
      have hfa' : Sf.find k r1 = some va := by
        rw [find_T, ite_eq_right (by omega), ite_eq_left hxk] at hfa; exact hfa
      have hfb' : Sf.find k (Sf.above x (T l2 y v2 r2)) = some vb := by
        rw [Sf.find_above, ite_eq_left hxk]; exact hfb
      have hwin : win k (pathTo k (T l1 x v1 r1)) (pathTo k (T l2 y v2 r2)) =
          win k (pathTo k r1) (pathTo k (Sf.above x (T l2 y v2 r2))) := by
        rw [pathTo_above hb hxk, pathTo_T k l1, ite_eq_right (by omega), ite_eq_left hxk]
        exact win_cons_of_lt hxk (fun z hz => by have := head_pathTo_T hz; omega)
      rw [find_T, ite_eq_right (by omega), ite_eq_left hxk, ← habove, hwin]
      exact ihf r1 _ va vb hr1 (Sf.isBST_above x hb) hfa' hfb'
  · -- The swap arm: the second tree becomes first and emits its smaller root.
    rw [ite_eq_right hlt]
    have hyx : y < x := by omega
    cases f with
    | zero => exact Or.inl rfl
    | succ g =>
    have ihg := ih g (by omega)
    rw [Sb_union_succ_T_T, ite_eq_right (by omega), ite_eq_left hyx]
    rcases Nat.lt_trichotomy k y with hky | rfl | hyk
    · have hbelow : Sf.below y (T l1 x v1 r1) = Sf.below y l1 := by
        simp [Sf.below, Nat.le_of_lt hyx]
      have hfb' : Sf.find k l2 = some vb := by rw [find_T, ite_eq_left hky] at hfb; exact hfb
      have hfa' : Sf.find k (Sf.below y (T l1 x v1 r1)) = some va := by
        rw [Sf.find_below, ite_eq_left hky]; exact hfa
      have hwin : win k (pathTo k (T l1 x v1 r1)) (pathTo k (T l2 y v2 r2)) =
          !(win k (pathTo k l2) (pathTo k (Sf.below y (T l1 x v1 r1)))) := by
        rw [pathTo_below ha hky, pathTo_T k l1, pathTo_T k l2, ite_eq_left (by omega), ite_eq_left hky,
          win, ite_eq_right hxy, ite_eq_right hlt, ite_eq_left hky]
      rw [find_T, ite_eq_left hky, ← hbelow, hwin]
      rcases ihg l2 _ vb va hl2 (Sf.isBST_below y ha) hfb' hfa' with h | h
      · exact Or.inl h
      · right; rw [h]; cases win k (pathTo k l2) (pathTo k (Sf.below y (T l1 x v1 r1))) <;> rfl
    · rw [find_T] at hfb
      simp at hfb
      subst hfb
      right
      rw [find_T, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), pathTo_T k l2,
        ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), pathTo_T, ite_eq_left hyx]
      simp [win, show ¬ x < k by omega]
    · have habove : Sf.above y (T l1 x v1 r1) = T (Sf.above y l1) x v1 r1 := by
        simp [Sf.above, show ¬ x ≤ y by omega]
      have hfb' : Sf.find k r2 = some vb := by
        rw [find_T, ite_eq_right (by omega), ite_eq_left hyk] at hfb; exact hfb
      have hfa' : Sf.find k (Sf.above y (T l1 x v1 r1)) = some va := by
        rw [Sf.find_above, ite_eq_left hyk]; exact hfa
      have hwin : win k (pathTo k (T l1 x v1 r1)) (pathTo k (T l2 y v2 r2)) =
          !(win k (pathTo k r2) (pathTo k (Sf.above y (T l1 x v1 r1)))) := by
        rw [pathTo_above ha hyk, pathTo_T k l2, ite_eq_right (by omega), ite_eq_left hyk]
        exact win_swap_of_lt hyk (fun z hz => by have := head_pathTo_T hz; omega)
      rw [find_T, ite_eq_right (by omega), ite_eq_left hyk, ← habove, hwin]
      rcases ihg r2 _ vb va hr2 (Sf.isBST_above y ha) hfb' hfa' with h | h
      · exact Or.inl h
      · right; rw [h]; cases win k (pathTo k r2) (pathTo k (Sf.above y (T l1 x v1 r1))) <;> rfl

/-! ## From the blind predicate to the merge -/

/-- The shape `t2ShapeAt` makes `t2` win the merge at `k`. -/
theorem win_of_t2ShapeAt {t1 t2 : Tree} {k : Nat} (h1 : isBST t1 = true) (h2 : isBST t2 = true)
    (hs : t2ShapeAt t1 t2 k = true) : win k (pathTo k t1) (pathTo k t2) = true := by
  unfold t2ShapeAt at hs
  rcases hd : dropCommonPrefix (pathTo k t1) (pathTo k t2) with ⟨pa, pb⟩
  rw [hd] at hs
  obtain ⟨hsa, hsb⟩ := dropCommonPrefix_sublist hd
  rw [← win_dropCommonPrefix hd]
  exact win_of_shape ((pathTo_pairwise k h1).sublist hsa) ((pathTo_pairwise k h2).sublist hsb)
    (fun a ha => ne_of_mem_pathTo (hsa.subset ha)) hs

/-- On a b-member, some key `k` of `t1` has a value `va` that the buggy union does not return:
it returns `t2`'s different value `vb`, or nothing. -/
theorem exists_wrong_key_of_member {x : Input} (hv : Valid x) (hm : member x = true) :
    ∃ k va vb, Sf.find k x.t1 = some va ∧ va ≠ vb ∧
      (Sf.find k (Sb_union_8.union x.t1 x.t2) = none ∨
        Sf.find k (Sb_union_8.union x.t1 x.t2) = some vb) := by
  obtain ⟨h1, h2⟩ := hv
  simp only [member, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.contains_iff_mem] at hm
  obtain ⟨k, hk1, ⟨hk2, hne⟩, hshape⟩ := hm
  obtain ⟨va, hva⟩ := (Sf.find_isSome_iff_mem_keys k h1).mpr hk1
  obtain ⟨vb, hvb⟩ := (Sf.find_isSome_iff_mem_keys k h2).mpr hk2
  rw [← Sf.find_eq_L_find k h1, ← Sf.find_eq_L_find k h2, hva, hvb] at hne
  have hU := find_union_eq_win k fuel x.t1 x.t2 va vb h1 h2 hva hvb
  rw [win_of_t2ShapeAt h1 h2 hshape, ite_eq_left rfl] at hU
  exact ⟨k, va, vb, hva, fun e => hne (e ▸ rfl), hU⟩

/-! ## The claims -/

/-- **Bug soundness (PROVED).** Every valid b-member fails P: UnionPost fails at the key
`member` names, for any fuel. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨k, va, vb, hva, hne, hU⟩ := exists_wrong_key_of_member hv hm
  rintro ⟨_, hpost, _⟩
  apply hpost k
  simp only [SpecSb_union_8.prop_UnionPost, implies, hv.1, ite_true, Sb_find_eq, hva]
  rcases hU with h | h <;> simp [h, eqb, Ne.symm hne]

/-- **Fix correctness (RESTRICTED to `Sf.size x.t1 < fuel`).** On every valid b-member, the
correct union satisfies P. (Sf recurses on `t1`'s subtrees, one fuel unit per level.) -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true)
    (hf : Sf.size x.t1 < fuel) : Pf x := by
  obtain ⟨h1, h2⟩ := hv
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [Holds, SpecSf.prop_UnionValid_valid h1 h2 hf]; simp
  · rw [Holds, SpecSf.prop_UnionPost_valid h1 h2 hf k]; simp
  · rw [Holds, SpecSf.prop_UnionModel_valid h1 h2 hf]; simp

/-- The smallest swap: no shared key, so not a b-member, yet the root order differs. -/
def fsWitness : Input := ⟨T E 1 0 E, T E 0 0 E⟩

/-- **Fix soundness (REFUTED).** A valid non-member on which the fix changes the output tree. -/
theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_union_8.union fsWitness.t1 fsWitness.t2 ≠ Sf.union fsWitness.t1 fsWitness.t2 :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The footprint r: the buggy recursion never reaches its swap arm (`k > k'`). On the arms it
does take, its recursive calls are Sf's (`Sf.below`/`Sf.above` of the second tree). -/
def noSwap : Tree → Tree → Bool
  | E, _ => true
  | T _ _ _ _, E => true
  | T l k _ r, T l' k' v' r' =>
    decide (k ≤ k') && noSwap l (Sf.below k (T l' k' v' r')) &&
      noSwap r (Sf.above k (T l' k' v' r'))

theorem below_of_forall_lt {c : Nat} {t : Tree} (h : ∀ z ∈ keys t, z < c) : Sf.below c t = t := by
  induction t with
  | E => rfl
  | T l x v r _ ihr =>
    have hx := h x (mem_keys_T.mpr (Or.inl rfl))
    simp only [Sf.below, ite_eq_right (show ¬ c ≤ x by omega),
      ihr (fun z hz => h z (mem_keys_T.mpr (Or.inr (Or.inr hz))))]

theorem above_of_forall_gt {c : Nat} {t : Tree} (h : ∀ z ∈ keys t, c < z) : Sf.above c t = t := by
  induction t with
  | E => rfl
  | T l x v r ihl _ =>
    have hx := h x (mem_keys_T.mpr (Or.inl rfl))
    simp only [Sf.above, ite_eq_right (show ¬ x ≤ c by omega),
      ihl (fun z hz => h z (mem_keys_T.mpr (Or.inr (Or.inl hz))))]

/-- With enough fuel for Sf, the two unions are equal exactly on `noSwap`. -/
theorem union_eq_iff_noSwap : ∀ (a b : Tree) (f : Nat), isBST a = true → isBST b = true →
    Sf.size a < f → (Sb_union_8.union_ a b f = Sf.union_ a b f ↔ noSwap a b = true) := by
  intro a
  induction a with
  | E =>
    intro b f _ _ hf
    cases f with
    | zero => simp [Sf.size] at hf
    | succ f => simp [Sb_union_8.union_, Sf.union_, noSwap]
  | T l1 x v1 r1 ihl ihr =>
    intro b f ha hb hf
    obtain ⟨hl1, hr1, _, _⟩ := (isBST_T_iff l1 x v1 r1).mp ha
    cases f with
    | zero => simp at hf
    | succ f =>
    cases b with
    | E => simp [Sb_union_8.union_, Sf.union_, noSwap]
    | T l2 y v2 r2 =>
    obtain ⟨hl2, hr2, hl2k, hr2k⟩ := (isBST_T_iff l2 y v2 r2).mp hb
    simp only [Sf.size] at hf
    have hsl : Sf.size l1 < f := by omega
    have hsr : Sf.size r1 < f := by omega
    rw [Sb_union_succ_T_T, Sf.union_succ_T_T, noSwap]
    by_cases hxy : x = y
    · subst hxy
      have hbelow : Sf.below x (T l2 x v2 r2) = l2 := by
        simp only [Sf.below, ite_eq_left (Nat.le_refl x)]; exact below_of_forall_lt hl2k
      have habove : Sf.above x (T l2 x v2 r2) = r2 := by
        simp only [Sf.above, ite_eq_left (Nat.le_refl x)]; exact above_of_forall_gt hr2k
      rw [ite_eq_left rfl, hbelow, habove, Tree.T.injEq, ihl l2 f hl1 hl2 hsl, ihr r2 f hr1 hr2 hsr]
      simp
    · rw [ite_eq_right hxy]
      by_cases hlt : x < y
      · have hbelow : Sf.below x (T l2 y v2 r2) = Sf.below x l2 := by
          simp [Sf.below, Nat.le_of_lt hlt]
        have habove : Sf.above x (T l2 y v2 r2) = T (Sf.above x l2) y v2 r2 := by
          simp [Sf.above, show ¬ y ≤ x by omega]
        rw [ite_eq_left hlt, ← hbelow, ← habove, Tree.T.injEq,
          ihl _ f hl1 (Sf.isBST_below x hb) hsl, ihr _ f hr1 (Sf.isBST_above x hb) hsr]
        simp [Nat.le_of_lt hlt]
      · -- The swap arm: Sb's output has the root `y`, or is empty; Sf's has the root `x`.
        rw [ite_eq_right hlt]
        have hyx : y < x := by omega
        simp only [show ¬ x ≤ y by omega, decide_false, Bool.false_and, Bool.false_eq_true,
          iff_false]
        cases f with
        | zero => exact fun h => Tree.noConfusion h
        | succ g =>
          rw [Sb_union_succ_T_T, ite_eq_right (by omega), ite_eq_left hyx, Tree.T.injEq]
          omega

/-- **Footprint, sound part.** With enough fuel for Sf, `noSwap` inputs have `Sb x = Sf x`. -/
theorem footprint_sound (x : Input) (hv : Valid x) (hf : Sf.size x.t1 < fuel)
    (hr : noSwap x.t1 x.t2 = true) : Sb_union_8.union x.t1 x.t2 = Sf.union x.t1 x.t2 :=
  (union_eq_iff_noSwap x.t1 x.t2 fuel hv.1 hv.2 hf).mpr hr

/-- **Footprint, exact part.** With enough fuel for Sf, every input outside `noSwap` has
`Sb x ≠ Sf x`. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hf : Sf.size x.t1 < fuel)
    (hr : noSwap x.t1 x.t2 = false) : Sb_union_8.union x.t1 x.t2 ≠ Sf.union x.t1 x.t2 :=
  fun h => by
    have := (union_eq_iff_noSwap x.t1 x.t2 fuel hv.1 hv.2 hf).mp h
    rw [hr] at this; exact Bool.false_ne_true this

/-- **b ⊆ ¬r.** Every valid b-member is outside the footprint (the fix changes its output). -/
theorem noSwap_false_of_member (x : Input) (hv : Valid x) (hf : Sf.size x.t1 < fuel)
    (hm : member x = true) : noSwap x.t1 x.t2 = false := by
  obtain ⟨k, va, vb, hva, hne, hU⟩ := exists_wrong_key_of_member hv hm
  rw [Bool.eq_false_iff]
  intro hr
  have hSf : Sf.find k (Sf.union x.t1 x.t2) = some va := by
    rw [Sf.find_union k hf, hva]; rfl
  rw [footprint_sound x hv hf hr, hSf] at hU
  rcases hU with h | h
  · cases h
  · exact hne (Option.some.inj h)

/-- **¬r ⊄ b, a pure shape change.** `fsWitness` is outside the footprint and outside b; the
fix changes the shape but not the in-order bindings. -/
theorem fsWitness_shape_only :
    noSwap fsWitness.t1 fsWitness.t2 = false ∧ member fsWitness = false ∧
      toList (Sb_union_8.union fsWitness.t1 fsWitness.t2) =
        toList (Sf.union fsWitness.t1 fsWitness.t2) := by
  decide

/-- A blind-predicate miss (from OUTCOME.md): valid, not a b-member, yet P fails (UnionPost at
key 2: the union keeps `t2`'s value 1). It lies in ¬r ∖ b: predicate incompleteness. -/
def missWitness : Input := ⟨T E 1 0 (T (T E 2 0 E) 4 0 E), T (T E 2 1 E) 3 0 E⟩

theorem missWitness_fails_P : Valid missWitness ∧ member missWitness = false ∧ ¬ P missWitness := by
  refine ⟨⟨by decide, by decide⟩, by decide, fun ⟨_, hpost, _⟩ => hpost 2 ?_⟩
  decide


/-! ## FC without the fuel bound: refuted on a left spine taller than the fuel -/

namespace FuelWitness

/-- The left spine with keys `1..n`, root `n`, every value `0`. -/
def leftSpine : Nat → Tree
  | 0 => E
  | n + 1 => T (leftSpine n) (n + 1) 0 E

theorem mem_keys_leftSpine {z : Nat} : ∀ {n : Nat}, z ∈ keys (leftSpine n) → 1 ≤ z ∧ z ≤ n
  | 0, h => absurd h (mem_keys_E z)
  | n + 1, h => by
    rcases mem_keys_T.mp h with rfl | h | h
    · omega
    · have := mem_keys_leftSpine h; omega
    · exact absurd h (mem_keys_E z)

theorem isBST_leftSpine : ∀ n, isBST (leftSpine n) = true
  | 0 => rfl
  | n + 1 => (isBST_T_iff _ _ _ _).mpr ⟨isBST_leftSpine n, rfl,
      fun z hz => by have := mem_keys_leftSpine hz; omega, fun z hz => absurd hz (mem_keys_E z)⟩

theorem find_one_leftSpine : ∀ n, Sf.find 1 (leftSpine (n + 1)) = some 0
  | 0 => rfl
  | n + 1 => by rw [leftSpine, find_T, ite_eq_left (by omega)]; exact find_one_leftSpine n

/-- Sf's union descends the spine one fuel unit per level: with less fuel than the spine's
height, the deepest key 1 is lost (as long as the other tree has key 0 and not key 1). -/
theorem find_one_union_leftSpine : ∀ (n f : Nat) (t : Tree), f < n →
    Sf.find 0 t = some 0 → Sf.find 1 t = none → Sf.find 1 (Sf.union_ (leftSpine n) t f) = none
  | 0, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | n + 1, 0, _, _, _, _ => rfl
  | n + 1, f + 1, t, hf, h0, h1 => by
    cases t with
    | E => simp [Sf.find] at h0
    | T l k v r =>
      rw [leftSpine, Sf.union_succ_T_T, find_T, ite_eq_left (by omega)]
      exact find_one_union_leftSpine n f _ (by omega)
        (by rw [Sf.find_below, ite_eq_left (by omega)]; exact h0)
        (by rw [Sf.find_below, h1]; simp)

/-- `t1` is a spine of height `fuel + 1`; `t2` shares its root key with another value. -/
def fcWitness : Input := ⟨leftSpine (fuel + 1), T E 0 0 (T E (fuel + 1) 1 E)⟩

end FuelWitness

open FuelWitness in
/-- **FC is REFUTED without the fuel bound.** `fcWitness` is a valid b-member (the shared root
key `fuel + 1`, right-turn shape) on which the correct union loses key 1. -/
theorem fix_correctness_refuted_without_fuel :
    Valid fcWitness ∧ member fcWitness = true ∧ ¬ Pf fcWitness := by
  have h1 : isBST fcWitness.t1 = true := isBST_leftSpine _
  have h2 : isBST fcWitness.t2 = true := by decide
  refine ⟨⟨h1, h2⟩, ?_, fun ⟨_, hpost, _⟩ => hpost 1 ?_⟩
  · have hroot : Sf.find (fuel + 1) fcWitness.t1 = some 0 := rfl
    have hpath : pathTo (fuel + 1) fcWitness.t1 = [] := rfl
    rw [member, List.any_eq_true]
    refine ⟨fuel + 1, mem_keys_T.mpr (Or.inl rfl), ?_⟩
    rw [← Sf.find_eq_L_find _ h1, hroot, t2ShapeAt, hpath]
    decide
  · simp only [SpecSf.prop_UnionPost, implies, h1, ite_true, Sf.union]
    have hlost : Sf.find 1 (Sf.union_ fcWitness.t1 fcWitness.t2 fuel) = none :=
      find_one_union_leftSpine (fuel + 1) fuel fcWitness.t2 (Nat.lt_succ_self _) rfl rfl
    have hkept : Sf.find 1 fcWitness.t1 = some 0 := find_one_leftSpine fuel
    rw [hkept, hlost]
    rfl

end BST.Claims.union_8
