import EtnaLean.BST.Claims.union_8.Pred
/-!
# BST/union_8: the buggy union along one key's two search paths

For a key `k` of both trees, `Sb_union_8.union_` decides which tree's value ends up at `k` by a
merge of the two search paths to `k` (`Claims.lean`, `find_union_eq_win`). `win k A B` is that
merge on the paths alone: `A` is the path of the first argument, `B` the path of the second, and
`win` is `true` when the output takes the second tree's value. The empty path stands for a tree
whose root is `k`.

One step of `union_` on roots `x` (first) and `y` (second):
* `x = y`: both descend to the same side, the first tree stays first;
* `x < y`: `x` is emitted and the second tree is restricted to `k`'s side of `x`;
* `x > y`: the swap arm, after which `y` is emitted from the second tree, now first.

This file proves, on lists only, that the blind predicate's two shapes force `win = true`.
-/

namespace BST.Claims.union_8

/-- The buggy union's merge along the search paths `A` (first tree) and `B` (second tree) to `k`:
`true` iff the output takes the second tree's value at `k`. -/
def win (k : Nat) : List Nat → List Nat → Bool
  | [], [] => false
  | [], y :: B => if y < k then !(win k B []) else false
  | x :: A, [] => if x < k then win k A [] else true
  | x :: A, y :: B =>
    if x = y then win k A B
    else if x < y then
      if k < x then win k A ((y :: B).filter fun z => decide (z < x))
      else win k A ((y :: B).filter fun z => decide (x < z))
    else
      if k < y then !(win k B ((x :: A).filter fun z => decide (z < y)))
      else !(win k B ((x :: A).filter fun z => decide (y < z)))
termination_by A B => A.length + B.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_nil]
  all_goals first
    | omega
    | (have := List.length_filter_le (fun z => decide (z < x)) (y :: B)
       simp only [List.length_cons] at this; omega)
    | (have := List.length_filter_le (fun z => decide (x < z)) (y :: B)
       simp only [List.length_cons] at this; omega)
    | (have := List.length_filter_le (fun z => decide (z < y)) (x :: A)
       simp only [List.length_cons] at this; omega)
    | (have := List.length_filter_le (fun z => decide (y < z)) (x :: A)
       simp only [List.length_cons] at this; omega)

/-- The order of a search path to `k`: a later key lies on `k`'s side of an earlier one. -/
def SearchOrder (k x y : Nat) : Prop := (k < x → y < x) ∧ (x < k → x < y)

/-! ## Equations of `win` -/

/-- Against a tree rooted at `k`, the first tree's value is lost exactly when its path reaches
a key at or above `k`. -/
theorem win_nil_right (k : Nat) (A : List Nat) : win k A [] = A.any fun x => !decide (x < k) := by
  induction A with
  | nil => simp [win]
  | cons x A ih =>
    rw [win]
    by_cases h : x < k <;> simp [h, ih]

/-- A first tree rooted at `k` keeps its value when the other path lies above `k`. -/
theorem win_nil_left_of_forall_gt {k : Nat} {C : List Nat} (h : ∀ c ∈ C, k < c) :
    win k [] C = false := by
  cases C with
  | nil => simp [win]
  | cons c C =>
    have := h c (List.mem_cons_self ..)
    simp [win, show ¬ c < k by omega]

/-- Equal heads are dropped: the common prefix of the paths does not change the merge. -/
theorem win_cons_cons_self (k x : Nat) (A B : List Nat) : win k (x :: A) (x :: B) = win k A B := by
  simp [win]

theorem win_dropCommonPrefix {k : Nat} {A B pa pb : List Nat}
    (h : dropCommonPrefix A B = (pa, pb)) : win k pa pb = win k A B := by
  induction A generalizing B with
  | nil => cases h; rfl
  | cons a A ih =>
    cases B with
    | nil => cases h; rfl
    | cons b B =>
      simp only [dropCommonPrefix] at h
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl] at h
        rw [ih h, win_cons_cons_self]
      · rw [ite_eq_right hab] at h
        cases h; rfl

theorem dropCommonPrefix_sublist {A B pa pb : List Nat} (h : dropCommonPrefix A B = (pa, pb)) :
    pa.Sublist A ∧ pb.Sublist B := by
  induction A generalizing B with
  | nil => cases h; exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | cons a A ih =>
    cases B with
    | nil => cases h; exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
    | cons b B =>
      simp only [dropCommonPrefix] at h
      by_cases hab : a = b
      · rw [ite_eq_left hab] at h
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨h1.cons a, h2.cons b⟩
      · rw [ite_eq_right hab] at h
        cases h; exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩

/-! ## A first path that turns left wins against a second path below `k` -/

/-- When the path `A` has a key above `k` and the path `B` stays below `k`, the tree of `B`
wins, whichever of the two is first. -/
theorem win_of_above_of_below (k : Nat) : ∀ (n : Nat) (A B : List Nat), A.length + B.length ≤ n →
    (∃ a ∈ A, k < a) → (∀ b ∈ B, b < k) → win k A B = true ∧ win k B A = false := by
  intro n
  induction n with
  | zero =>
    intro A B hn hA _
    obtain ⟨a, ha, _⟩ := hA
    cases A with
    | nil => simp at ha
    | cons _ _ => simp at hn
  | succ n ih =>
    intro A B hn hA hB
    obtain ⟨a, ha, hka⟩ := hA
    cases A with
    | nil => simp at ha
    | cons x A =>
      cases B with
      | nil =>
        refine ⟨?_, ?_⟩
        · rw [win_nil_right, List.any_eq_true]
          exact ⟨a, ha, by simp; omega⟩
        · rw [win]
          by_cases hx : x < k
          · have ha' : a ∈ A := by
              rcases List.mem_cons.mp ha with rfl | h
              · omega
              · exact h
            rw [ite_eq_left hx, win_nil_right]
            have : A.any (fun x => !decide (x < k)) = true :=
              List.any_eq_true.mpr ⟨a, ha', by simp; omega⟩
            simp [this]
          · rw [ite_eq_right hx]
      | cons y B =>
        have hy : y < k := hB y (List.mem_cons_self ..)
        have hB' : ∀ b ∈ B, b < k := fun b hb => hB b (List.mem_cons_of_mem _ hb)
        -- The key above `k` is not a head below `k`.
        have haA : x < k → a ∈ A := fun hx => by
          rcases List.mem_cons.mp ha with rfl | h
          · omega
          · exact h
        have hlen : A.length + B.length ≤ n := by simp at hn; omega
        have hfilter : ∀ (p : Nat → Bool) (L : List Nat), (∀ b ∈ L, b < k) →
            ∀ b ∈ L.filter p, b < k := fun p L hL b hb => hL b (List.mem_filter.mp hb).1
        refine ⟨?_, ?_⟩
        · rw [win]
          by_cases hxy : x = y
          · subst hxy
            rw [ite_eq_left rfl]
            exact (ih A B hlen ⟨a, haA hy, hka⟩ hB').1
          · rw [ite_eq_right hxy]
            by_cases hlt : x < y
            · rw [ite_eq_left hlt, ite_eq_right (by omega)]
              refine (ih A _ ?_ ⟨a, haA (by omega), hka⟩ (hfilter _ _ hB)).1
              have := List.length_filter_le (fun z => decide (x < z)) (y :: B)
              simp at this hn; omega
            · rw [ite_eq_right hlt, ite_eq_right (by omega)]
              have h := (ih ((x :: A).filter fun z => decide (y < z)) B ?_
                ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (show y < a by omega)⟩, hka⟩ hB').2
              · simp [h]
              · have := List.length_filter_le (fun z => decide (y < z)) (x :: A)
                simp at this hn; omega
        · rw [win]
          by_cases hxy : y = x
          · subst hxy
            rw [ite_eq_left rfl]
            exact (ih A B hlen ⟨a, haA hy, hka⟩ hB').2
          · rw [ite_eq_right hxy]
            by_cases hlt : y < x
            · rw [ite_eq_left hlt, ite_eq_right (by omega)]
              refine (ih ((x :: A).filter fun z => decide (y < z)) B ?_
                ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (show y < a by omega)⟩, hka⟩ hB').2
              have := List.length_filter_le (fun z => decide (y < z)) (x :: A)
              simp at this hn; omega
            · rw [ite_eq_right hlt, ite_eq_right (by omega)]
              have h := (ih A ((y :: B).filter fun z => decide (x < z)) ?_ ⟨a, haA (by omega), hka⟩
                (hfilter _ _ hB)).1
              · simp [h]
              · have := List.length_filter_le (fun z => decide (x < z)) (y :: B)
                simp at this hn; omega

/-! ## Two paths below `k`: the largest key on only one path decides -/

/-- `topOfDifferenceIn` as a proposition. -/
theorem topOfDifferenceIn_iff (pa pb : List Nat) :
    topOfDifferenceIn pa pb = true ↔ ∃ b ∈ pb, b ∉ pa ∧ ∀ a ∈ pa, a ∈ pb ∨ a < b := by
  simp [topOfDifferenceIn]

/-- Among the keys of `L` satisfying `Q`, if any, there is a largest one. -/
theorem exists_max_of_exists (Q : Nat → Prop) :
    ∀ L : List Nat, (∃ z ∈ L, Q z) → ∃ m ∈ L, Q m ∧ ∀ d ∈ L, Q d → d ≤ m := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons x L ih =>
    intro ⟨z, hz, hQz⟩
    by_cases hL : ∃ z ∈ L, Q z
    · obtain ⟨m, hm, hQm, hmax⟩ := ih hL
      by_cases hx : Q x ∧ m < x
      · refine ⟨x, List.mem_cons_self .., hx.1, fun d hd hQd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_refl _
        · have := hmax d hd hQd; omega
      · refine ⟨m, List.mem_cons_of_mem _ hm, hQm, fun d hd hQd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_of_not_lt (fun h => hx ⟨hQd, h⟩)
        · exact hmax d hd hQd
    · have hzx : z = x := by
        rcases List.mem_cons.mp hz with h | h
        · exact h
        · exact absurd ⟨z, h, hQz⟩ hL
      subst hzx
      refine ⟨z, List.mem_cons_self .., hQz, fun d hd hQd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.le_refl _
      · exact absurd ⟨d, hd, hQd⟩ hL

/-- If the two key sets differ, the largest key on only one path lies on one of them. -/
theorem topOfDifferenceIn_total {B C : List Nat}
    (h : ∃ z, (z ∈ B ∧ z ∉ C) ∨ (z ∈ C ∧ z ∉ B)) :
    topOfDifferenceIn B C = true ∨ topOfDifferenceIn C B = true := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨m, _, hQm, hmax⟩ := exists_max_of_exists (fun d => (d ∈ B ∧ d ∉ C) ∨ (d ∈ C ∧ d ∉ B))
    (B ++ C) ⟨z, by rcases hz with h | h <;> simp [h.1], hz⟩
  rw [topOfDifferenceIn_iff, topOfDifferenceIn_iff]
  rcases hQm with ⟨hmB, hmC⟩ | ⟨hmC, hmB⟩
  · refine Or.inr ⟨m, hmB, hmC, fun a ha => ?_⟩
    by_cases haB : a ∈ B
    · exact Or.inl haB
    · have := hmax a (by simp [ha]) (Or.inr ⟨ha, haB⟩)
      have : a ≠ m := fun e => hmC (e ▸ ha)
      right; omega
  · refine Or.inl ⟨m, hmC, hmB, fun a ha => ?_⟩
    by_cases haC : a ∈ C
    · exact Or.inl haC
    · have := hmax a (by simp [ha]) (Or.inl ⟨ha, haC⟩)
      have : a ≠ m := fun e => hmB (e ▸ ha)
      right; omega

/-- A key on both paths does not change the comparison. -/
theorem topOfDifferenceIn_cons_cons {x : Nat} {A B : List Nat} (hA : x ∉ A) (hB : x ∉ B) :
    topOfDifferenceIn (x :: A) (x :: B) = topOfDifferenceIn A B := by
  apply Bool.eq_iff_iff.mpr
  rw [topOfDifferenceIn_iff, topOfDifferenceIn_iff]
  constructor
  · rintro ⟨b, hb, hbA, hall⟩
    have hbx : b ≠ x := fun e => hbA (e ▸ List.mem_cons_self ..)
    refine ⟨b, (List.mem_cons.mp hb).resolve_left hbx, fun h => hbA (List.mem_cons_of_mem _ h),
      fun a ha => ?_⟩
    rcases hall a (List.mem_cons_of_mem _ ha) with h | h
    · have hax : a ≠ x := fun e => hA (e ▸ ha)
      exact Or.inl ((List.mem_cons.mp h).resolve_left hax)
    · exact Or.inr h
  · rintro ⟨b, hb, hbA, hall⟩
    have hbx : b ≠ x := fun e => hB (e ▸ hb)
    refine ⟨b, List.mem_cons_of_mem _ hb, ?_, fun a ha => ?_⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact hbx h
      · exact hbA h
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl (List.mem_cons_self ..)
      · rcases hall a ha with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-- A first-path key below every second-path key does not change the comparison. -/
theorem topOfDifferenceIn_cons_left {x : Nat} {A pb : List Nat} (hx : ∀ b ∈ pb, x < b) :
    topOfDifferenceIn (x :: A) pb = topOfDifferenceIn A pb := by
  apply Bool.eq_iff_iff.mpr
  rw [topOfDifferenceIn_iff, topOfDifferenceIn_iff]
  constructor
  · rintro ⟨b, hb, hbA, hall⟩
    exact ⟨b, hb, fun h => hbA (List.mem_cons_of_mem _ h),
      fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩
  · rintro ⟨b, hb, hbA, hall⟩
    have hxb := hx b hb
    refine ⟨b, hb, ?_, fun a ha => ?_⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      · exact hbA h
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr hxb
      · exact hall a ha

/-- A second-path key below every other key swaps the roles: the largest key on only one path
is on the second path iff it is not on the first. -/
theorem topOfDifferenceIn_cons_right {y : Nat} {pa B : List Nat} (hya : ∀ a ∈ pa, y < a)
    (hyB : y ∉ B) : topOfDifferenceIn pa (y :: B) = !topOfDifferenceIn B pa := by
  have hyA : y ∉ pa := fun h => Nat.lt_irrefl _ (hya y h)
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', ← Bool.not_eq_true, topOfDifferenceIn_iff, topOfDifferenceIn_iff]
  constructor
  · rintro ⟨b, hb, hbA, hall⟩ ⟨c, hc, hcB, hall'⟩
    have hcy : c ≠ y := fun e => hyA (e ▸ hc)
    have hcb : c < b := by
      rcases hall c hc with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h hcy
        · exact absurd h hcB
      · exact h
    rcases List.mem_cons.mp hb with rfl | hb
    · have := hya c hc; omega
    · rcases hall' b hb with h | h
      · exact hbA h
      · omega
  · intro hn
    by_cases hdiff : ∃ z, (z ∈ B ∧ z ∉ pa) ∨ (z ∈ pa ∧ z ∉ B)
    · rcases topOfDifferenceIn_total hdiff with h | h
      · rw [topOfDifferenceIn_iff] at h; exact absurd h hn
      · rw [topOfDifferenceIn_iff] at h
        obtain ⟨b, hb, hbA, hall⟩ := h
        exact ⟨b, List.mem_cons_of_mem _ hb, hbA, fun a ha =>
          (hall a ha).imp_left (List.mem_cons_of_mem _)⟩
    · refine ⟨y, List.mem_cons_self .., hyA, fun a ha => Or.inl (List.mem_cons_of_mem _ ?_)⟩
      by_cases haB : a ∈ B
      · exact haB
      · exact absurd ⟨a, Or.inr ⟨ha, haB⟩⟩ hdiff

/-- Two increasing paths below `k`: the merge is won by the tree owning the largest key that
lies on only one path. -/
theorem win_eq_topOfDifferenceIn (k : Nat) : ∀ (n : Nat) (A B : List Nat),
    A.length + B.length ≤ n → A.Pairwise (· < ·) → B.Pairwise (· < ·) →
    (∀ a ∈ A, a < k) → (∀ b ∈ B, b < k) → win k A B = topOfDifferenceIn A B := by
  intro n
  induction n with
  | zero =>
    intro A B hn _ _ _ _
    cases A <;> cases B <;> simp at hn
    simp [win, topOfDifferenceIn]
  | succ n ih =>
    intro A B hn hAs hBs hA hB
    cases A with
    | nil =>
      cases B with
      | nil => simp [win, topOfDifferenceIn]
      | cons y B =>
        have hy := hB y (List.mem_cons_self ..)
        have : B.any (fun x => !decide (x < k)) = false := by
          rw [Bool.eq_false_iff]
          intro h
          obtain ⟨b, hb, hbk⟩ := List.any_eq_true.mp h
          have := hB b (List.mem_cons_of_mem _ hb)
          simp at hbk; omega
        simp [win, hy, win_nil_right, this, topOfDifferenceIn]
    | cons x A =>
      have hx := hA x (List.mem_cons_self ..)
      cases B with
      | nil =>
        have : A.any (fun x => !decide (x < k)) = false := by
          rw [Bool.eq_false_iff]
          intro h
          obtain ⟨a, ha, hak⟩ := List.any_eq_true.mp h
          have := hA a (List.mem_cons_of_mem _ ha)
          simp at hak; omega
        simp [hx, win_nil_right, this, topOfDifferenceIn]
      | cons y B =>
        obtain ⟨hxA, hAs'⟩ := List.pairwise_cons.mp hAs
        obtain ⟨hyB, hBs'⟩ := List.pairwise_cons.mp hBs
        have hA' : ∀ a ∈ A, a < k := fun a ha => hA a (List.mem_cons_of_mem _ ha)
        have hB' : ∀ b ∈ B, b < k := fun b hb => hB b (List.mem_cons_of_mem _ hb)
        have hlen : A.length + B.length ≤ n := by simp at hn; omega
        rw [win]
        by_cases hxy : x = y
        · subst hxy
          rw [ite_eq_left rfl, ih A B hlen hAs' hBs' hA' hB', topOfDifferenceIn_cons_cons
            (fun h => Nat.lt_irrefl _ (hxA x h)) (fun h => Nat.lt_irrefl _ (hyB x h))]
        · rw [ite_eq_right hxy]
          by_cases hlt : x < y
          · have hall : ∀ b ∈ y :: B, x < b := fun b hb => by
              rcases List.mem_cons.mp hb with rfl | hb
              · exact hlt
              · exact Nat.lt_trans hlt (hyB b hb)
            have hf : ((y :: B).filter fun z => decide (x < z)) = y :: B :=
              List.filter_eq_self.mpr (fun b hb => by simpa using hall b hb)
            rw [ite_eq_left hlt, ite_eq_right (by omega), hf,
              ih A (y :: B) (by simp at hn ⊢; omega) hAs' hBs hA' hB,
              topOfDifferenceIn_cons_left hall]
          · have hyx : y < x := by omega
            have hall : ∀ a ∈ x :: A, y < a := fun a ha => by
              rcases List.mem_cons.mp ha with rfl | ha
              · exact hyx
              · exact Nat.lt_trans hyx (hxA a ha)
            have hf : ((x :: A).filter fun z => decide (y < z)) = x :: A :=
              List.filter_eq_self.mpr (fun a ha => by simpa using hall a ha)
            rw [ite_eq_right hlt, ite_eq_right (by omega), hf,
              ih B (x :: A) (by simp at hn ⊢; omega) hBs' hAs hB' hA,
              topOfDifferenceIn_cons_right hall (fun h => Nat.lt_irrefl _ (hyB y h))]

/-! ## The blind predicate's shapes force the second tree's value -/

/-- A search path below `k` increases. -/
theorem pairwise_lt_of_searchOrder {k : Nat} {P : List Nat} (hP : P.Pairwise (SearchOrder k))
    (hk : ∀ a ∈ P, a < k) : P.Pairwise (· < ·) :=
  hP.imp_of_mem (fun ha _ h => h.2 (hk _ ha))

/-- On two search paths to `k` (common prefix removed), the right-turn or left-turn shape of
`t2ShapeAt` makes the second tree win the merge. -/
theorem win_of_shape {k : Nat} {pa pb : List Nat} (hpa : pa.Pairwise (SearchOrder k))
    (hpb : pb.Pairwise (SearchOrder k)) (hnea : ∀ a ∈ pa, a ≠ k)
    (h : (rightTurnShape k pa pb || leftTurnShape k pa pb) = true) : win k pa pb = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · -- Right-turn shape: the second path stays below `k`.
    simp only [rightTurnShape, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hb, hturn⟩ := h
    by_cases habove : ∃ a ∈ pa, k < a
    · exact (win_of_above_of_below k _ pa pb (Nat.le_refl _) habove hb).1
    · have hturn : topOfDifferenceIn pa pb = true := by
        rcases hturn with h | h
        · obtain ⟨a, ha, hka⟩ := List.any_eq_true.mp h
          exact absurd ⟨a, ha, by simpa using hka⟩ habove
        · exact h
      have ha : ∀ a ∈ pa, a < k := fun a ha => by
        have := hnea a ha
        have : ¬ k < a := fun h => habove ⟨a, ha, h⟩
        omega
      rw [win_eq_topOfDifferenceIn k _ pa pb (Nat.le_refl _) (pairwise_lt_of_searchOrder hpa ha)
        (pairwise_lt_of_searchOrder hpb hb) ha hb, hturn]
  · -- Left-turn shape: the second root `b` is emitted first, and the first path stays above.
    match pa, pb, h with
    | a :: as, [b], h =>
      simp only [leftTurnShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hkb, hba⟩, hall⟩ := h
      rw [win, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hkb,
        win_nil_left_of_forall_gt (fun c hc => hall c (List.mem_filter.mp hc).1)]
      rfl
    | [], _, h => simp [leftTurnShape] at h
    | _ :: _, [], h => simp [leftTurnShape] at h
    | _ :: _, _ :: _ :: _, h => simp [leftTurnShape] at h

end BST.Claims.union_8
