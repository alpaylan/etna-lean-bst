import EtnaLean.BST.Claims.union_7.Pred
import EtnaLean.BST.Lib.Sf
/-!
# BST/union_7: bug soundness, fix correctness and fix soundness

Mutant `union_7` does not split either tree at the other's root when the roots differ. On two
nodes with roots `k < k'` it returns `T l k v (T (union_ r l' f) k' v' r')`; with `k > k'` it
swaps the arguments (spending one unit of fuel) and takes the `<` arm on the swapped pair.

- `mem_keys_Sb_union_`, `mem_keys_Sb_union_of_lt`: the buggy union keeps only keys of its
  arguments, and with fuel above `size a + size b` it keeps all of them. (The swap spends fuel
  without shrinking the trees, but it is always followed by a step that drops both roots, so the
  total size is enough.)
- `isBST_Sb_union_eq_false_of_cross`: when the roots cross (`rootsCross`), the key that crosses
  lands on the wrong side of a root, so the buggy output is not a BST.
- `Sb_union_eq_Sf_union_iff_agree`: the exact footprint of the fix on BSTs, `agree` (the Rocq
  proof guide's `Agree`): the outputs are equal iff, descending through equal roots, every pair
  of differing roots has the smaller root in the left argument, with an empty right subtree, and
  below every key of the right argument.
- `bug_sound_refuted_without_fuel_bound`, `fix_correct_refuted_without_fuel_bound`: the fuel
  hypotheses of BS and FC are needed; witnesses of about 10^5 nodes (left spines) where fuel
  exhaustion drops a key, proved over a symbolic spine length.
-/

namespace BST.Claims.union_7
open BST Tree BST.SpecLib Etna

/-! ## One step of the buggy `union_` -/

theorem Sb_union_succ_eq (l : Tree) (k v : Nat) (r l' : Tree) (v' : Nat) (r' : Tree) (f : Nat) :
    Sb_union_7.union_ (T l k v r) (T l' k v' r') (f + 1) =
      T (Sb_union_7.union_ l l' f) k v (Sb_union_7.union_ r r' f) := by
  simp [Sb_union_7.union_]

theorem Sb_union_succ_lt {l r l' r' : Tree} {k v k' v' : Nat} (f : Nat) (h : k < k') :
    Sb_union_7.union_ (T l k v r) (T l' k' v' r') (f + 1) =
      T l k v (T (Sb_union_7.union_ r l' f) k' v' r') := by
  simp [Sb_union_7.union_, h, Nat.ne_of_lt h]

theorem Sb_union_succ_gt {l r l' r' : Tree} {k v k' v' : Nat} (f : Nat) (h : k' < k) :
    Sb_union_7.union_ (T l k v r) (T l' k' v' r') (f + 1) =
      Sb_union_7.union_ (T l' k' v' r') (T l k v r) f := by
  simp [Sb_union_7.union_, Nat.ne_of_gt h, Nat.not_lt_of_gt h]

theorem Sb_union_E_left (b : Tree) (f : Nat) : Sb_union_7.union_ E b (f + 1) = b := by
  simp [Sb_union_7.union_]

theorem Sb_union_E_right (a : Tree) (f : Nat) : Sb_union_7.union_ a E (f + 1) = a := by
  cases a <;> simp [Sb_union_7.union_]

/-! ## Keys of the buggy `union_` -/

/-- The buggy union has only keys of its arguments (any fuel). -/
theorem mem_keys_Sb_union_ {x : Nat} {a b : Tree} {f : Nat}
    (h : x ∈ keys (Sb_union_7.union_ a b f)) : x ∈ keys a ∨ x ∈ keys b := by
  induction f generalizing a b with
  | zero => simp [Sb_union_7.union_, keys] at h
  | succ f ih =>
    cases a with
    | E => rw [Sb_union_E_left] at h; exact Or.inr h
    | T l k v r =>
      cases b with
      | E => rw [Sb_union_E_right] at h; exact Or.inl h
      | T l' k' v' r' =>
        rcases Nat.lt_trichotomy k k' with hlt | rfl | hgt
        · rw [Sb_union_succ_lt f hlt] at h
          simp only [mem_keys_T] at h ⊢
          rcases h with h | h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · rcases ih h with h | h
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rw [Sb_union_succ_eq] at h
          simp only [mem_keys_T] at h ⊢
          rcases h with h | h | h
          · exact Or.inl (Or.inl h)
          · rcases ih h with h | h
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inl h))
          · rcases ih h with h | h
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr (Or.inr h))
        · rw [Sb_union_succ_gt f hgt] at h
          exact (ih h).symm

/-- One `<` step keeps every key, given that the inner call `union_ r l' g` keeps the keys of
`r` and `l'`. -/
theorem mem_keys_Sb_union_succ_lt {x : Nat} {l r l' r' : Tree} {k v k' v' : Nat} (g : Nat)
    (hkk : k < k') (hinner : x ∈ keys r ∨ x ∈ keys l' → x ∈ keys (Sb_union_7.union_ r l' g))
    (h : x ∈ keys (T l k v r) ∨ x ∈ keys (T l' k' v' r')) :
    x ∈ keys (Sb_union_7.union_ (T l k v r) (T l' k' v' r') (g + 1)) := by
  rw [Sb_union_succ_lt g hkk]
  simp only [mem_keys_T] at h ⊢
  rcases h with (h | h | h) | (h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hinner (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hinner (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- With fuel above the total size, the buggy union keeps every key of its arguments. -/
theorem mem_keys_Sb_union_of_lt {x : Nat} :
    ∀ {f : Nat} {a b : Tree}, Sf.size a + Sf.size b < f → x ∈ keys a ∨ x ∈ keys b →
      x ∈ keys (Sb_union_7.union_ a b f)
  | 0, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, E, b, _, h => by
    rw [Sb_union_E_left]
    exact h.resolve_left (mem_keys_E x)
  | f + 1, T l k v r, E, _, h => by
    rw [Sb_union_E_right]
    exact h.resolve_right (mem_keys_E x)
  | f + 1, T l k v r, T l' k' v' r', hf, h => by
    simp only [Sf.size] at hf
    rcases Nat.lt_trichotomy k k' with hkk | rfl | hkk
    · exact mem_keys_Sb_union_succ_lt f hkk (mem_keys_Sb_union_of_lt (by omega)) h
    · rw [Sb_union_succ_eq]
      simp only [mem_keys_T] at h ⊢
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (mem_keys_Sb_union_of_lt (by omega) (Or.inl h)))
      · exact Or.inr (Or.inr (mem_keys_Sb_union_of_lt (by omega) (Or.inl h)))
      · exact Or.inl h
      · exact Or.inr (Or.inl (mem_keys_Sb_union_of_lt (by omega) (Or.inr h)))
      · exact Or.inr (Or.inr (mem_keys_Sb_union_of_lt (by omega) (Or.inr h)))
    · -- the swap spends one unit of fuel; the `<` step after it drops both roots.
      rw [Sb_union_succ_gt f hkk]
      cases f with
      | zero => omega
      | succ g => exact mem_keys_Sb_union_succ_lt g hkk (mem_keys_Sb_union_of_lt (by omega)) h.symm
termination_by f => f

/-! ## Bug soundness -/

theorem exists_of_hasKeyLe {k : Nat} {t : Tree} (h : hasKeyLe k t = true) :
    ∃ j ∈ keys t, j ≤ k := by
  simpa [hasKeyLe] using h

theorem exists_of_hasKeyGe {k : Nat} {t : Tree} (h : hasKeyGe k t = true) :
    ∃ j ∈ keys t, k ≤ j := by
  simpa [hasKeyGe] using h

/-- When the roots cross (`ks < kb`, and `lb` has a key `≤ ks` or `rs` a key `≥ kb`), one step
of the buggy union is not a BST: a key `j ≤ ks` of `lb` lands right of `ks`, or a key `j ≥ kb`
of `rs` lands left of `kb` (both stay in `union_ rs lb f`, which has enough fuel). -/
theorem isBST_Sb_union_eq_false_of_cross {ls rs lb rb : Tree} {ks vs kb vb : Nat} (f : Nat)
    (hlt : ks < kb) (hcross : hasKeyLe ks lb = true ∨ hasKeyGe kb rs = true)
    (hf : Sf.size rs + Sf.size lb < f) :
    isBST (Sb_union_7.union_ (T ls ks vs rs) (T lb kb vb rb) (f + 1)) = false := by
  rw [Sb_union_succ_lt f hlt]
  cases hbst : isBST (T ls ks vs (T (Sb_union_7.union_ rs lb f) kb vb rb)) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, hright, _, hks⟩ := (isBST_T_iff _ _ _ _).mp hbst
    obtain ⟨_, _, hkb, _⟩ := (isBST_T_iff _ _ _ _).mp hright
    rcases hcross with h | h
    · obtain ⟨j, hj, hjk⟩ := exists_of_hasKeyLe h
      have hm := mem_keys_Sb_union_of_lt hf (Or.inr hj)
      have := hks j (mem_keys_T.mpr (Or.inr (Or.inl hm)))
      omega
    · obtain ⟨j, hj, hjk⟩ := exists_of_hasKeyGe h
      have := hkb j (mem_keys_Sb_union_of_lt hf (Or.inl hj))
      omega

theorem fuel_eq : fuel = 99998 + 1 + 1 := rfl

/-- On a member input with enough fuel, the buggy union is not a BST. -/
theorem isBST_Sb_union_eq_false_of_member {x : Input} (hb : member x = true)
    (hf : Sf.size x.t1 + Sf.size x.t2 < fuel) :
    isBST (Sb_union_7.union x.t1 x.t2) = false := by
  rcases x with ⟨t1, t2⟩
  cases t1 with
  | E => simp [member, rootsCross] at hb
  | T l k v r =>
    cases t2 with
    | E => simp [member, rootsCross] at hb
    | T l' k' v' r' =>
      simp only [Sf.size] at hf
      simp only [member, rootsCross, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
      simp only [Sb_union_7.union]
      rcases hb with ⟨hlt, hcross⟩ | ⟨hgt, hcross⟩
      · rw [fuel_eq]
        exact isBST_Sb_union_eq_false_of_cross _ hlt hcross (by rw [fuel_eq] at hf; omega)
      · rw [fuel_eq, Sb_union_succ_gt _ hgt]
        exact isBST_Sb_union_eq_false_of_cross _ hgt hcross (by rw [fuel_eq] at hf; omega)

/-- **BS (RESTRICTED: `Sf.size x.t1 + Sf.size x.t2 < fuel`).** On a valid input whose roots
cross, the buggy code fails P: its union is not a BST, so `UnionValid` fails. The hypothesis
keeps the crossing key from being lost to fuel exhaustion. -/
theorem bug_sound (x : Input) (hv : Valid x) (hb : member x = true)
    (hf : Sf.size x.t1 + Sf.size x.t2 < fuel) : ¬ P x := by
  intro ⟨hvalid, _, _⟩
  apply hvalid
  simp [SpecSb_union_7.prop_UnionValid, implies, hv.1, hv.2,
    isBST_Sb_union_eq_false_of_member hb hf]

/-! ## Fix correctness -/

/-- The correct code satisfies P on every valid input whose left tree is smaller than the fuel,
by the library's item-6 theorems. -/
theorem Pf_of_valid (x : Input) (hv : Valid x) (hf : Sf.size x.t1 < fuel) : Pf x :=
  ⟨by simp [Holds, SpecSf.prop_UnionValid_valid hv.1 hv.2 hf],
   fun k => by simp [Holds, SpecSf.prop_UnionPost_valid hv.1 hv.2 hf k],
   by simp [Holds, SpecSf.prop_UnionModel_valid hv.1 hv.2 hf]⟩

/-- **FC (RESTRICTED: `Sf.size x.t1 < fuel`).** On a valid member input whose left tree is
smaller than the fuel, the correct code satisfies P (b is not used). -/
theorem fix_correct (x : Input) (hv : Valid x) (_hb : member x = true)
    (hf : Sf.size x.t1 < fuel) : Pf x :=
  Pf_of_valid x hv hf

/-! ## Fix soundness: refuted -/

/-- The smallest valid input outside b where the fix changes the output: the buggy union swaps
the arguments and returns `T E 0 0 (T E 1 0 E)`, the correct one `T (T E 0 0 E) 1 0 E`. -/
def fixSoundWitness : Input := ⟨T E 1 0 E, T E 0 0 E⟩

/-- **FS (REFUTED).** -/
theorem fix_sound_refuted :
    Valid fixSoundWitness ∧ member fixSoundWitness = false ∧
      Sb_union_7.union fixSoundWitness.t1 fixSoundWitness.t2 ≠
        Sf.union fixSoundWitness.t1 fixSoundWitness.t2 :=
  ⟨by unfold Valid; decide, by decide, by decide⟩

/-! ## The exact footprint of the fix -/

/-- r(t1, t2): the buggy and the correct union agree. Through equal roots, both sides recurse;
at the first differing roots, the left root must be the smaller one, its right subtree empty,
and every key of the right tree above it. -/
def agree : Tree → Tree → Bool
  | E, _ => true
  | T _ _ _ _, E => true
  | T l1 k1 _ r1, T l2 k2 v2 r2 =>
    if k1 = k2 then agree l1 l2 && agree r1 r2
    else decide (k1 < k2) && decide (r1 = E) && !hasKeyLe k1 (T l2 k2 v2 r2)

theorem Sf_below_eq_self {k : Nat} {t : Tree} (h : ∀ j ∈ keys t, j < k) : Sf.below k t = t := by
  induction t with
  | E => rfl
  | T l k' v r _ ihr =>
    have hk := h k' (mem_keys_T.mpr (Or.inl rfl))
    simp only [Sf.below, Nat.not_le_of_gt hk, ite_false]
    rw [ihr (fun j hj => h j (mem_keys_T.mpr (Or.inr (Or.inr hj))))]

theorem Sf_above_eq_self {k : Nat} {t : Tree} (h : ∀ j ∈ keys t, k < j) : Sf.above k t = t := by
  induction t with
  | E => rfl
  | T l k' v r ihl _ =>
    have hk := h k' (mem_keys_T.mpr (Or.inl rfl))
    simp only [Sf.above, Nat.not_le_of_gt hk, ite_false]
    rw [ihl (fun j hj => h j (mem_keys_T.mpr (Or.inr (Or.inl hj))))]

theorem Sf_below_eq_E {k : Nat} {t : Tree} (h : ∀ j ∈ keys t, k < j) : Sf.below k t = E := by
  induction t with
  | E => rfl
  | T l k' v r ihl _ =>
    have hk := h k' (mem_keys_T.mpr (Or.inl rfl))
    simp only [Sf.below, Nat.le_of_lt hk, ite_true]
    exact ihl (fun j hj => h j (mem_keys_T.mpr (Or.inr (Or.inl hj))))

theorem Sf_union_E_left (b : Tree) (f : Nat) : Sf.union_ E b (f + 1) = b := by
  simp [Sf.union_]

theorem Sf_union_E_right (a : Tree) (f : Nat) : Sf.union_ a E (f + 1) = a := by
  cases a <;> simp [Sf.union_]

theorem hasKeyLe_eq_false_iff {k : Nat} {t : Tree} :
    hasKeyLe k t = false ↔ ∀ j ∈ keys t, k < j := by
  simp [hasKeyLe]

/-- The fix's exact footprint on BSTs with enough fuel: the buggy and the correct union are equal
iff `agree`. -/
theorem Sb_union_eq_Sf_union_iff_agree {a : Tree} :
    ∀ {b : Tree} {f : Nat}, isBST a = true → isBST b = true → Sf.size a + Sf.size b < f →
      (Sb_union_7.union_ a b f = Sf.union_ a b f ↔ agree a b = true) := by
  induction a with
  | E =>
    intro b f _ _ hf
    cases f with
    | zero => omega
    | succ f => simp [Sb_union_E_left, Sf_union_E_left, agree]
  | T l1 k1 v1 r1 ihl ihr =>
    intro b f ha hb hf
    cases f with
    | zero => omega
    | succ f =>
      cases b with
      | E => simp [Sb_union_E_right, Sf_union_E_right, agree]
      | T l2 k2 v2 r2 =>
        simp only [Sf.size] at hf
        obtain ⟨hl1, hr1, hl1k, hr1k⟩ := (isBST_T_iff _ _ _ _).mp ha
        obtain ⟨hl2, hr2, hl2k, hr2k⟩ := (isBST_T_iff _ _ _ _).mp hb
        rw [Sf.union_succ_T_T]
        rcases Nat.lt_trichotomy k1 k2 with hlt | rfl | hgt
        · -- `k1 < k2`: equal iff `r1 = E` and every key of the right tree is above `k1`.
          rw [Sb_union_succ_lt f hlt]
          simp only [agree, Nat.ne_of_lt hlt, ite_false, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hasKeyLe_eq_false_iff]
          constructor
          · intro heq
            have hsf := Sf.isBST_union_ (b := T l2 k2 v2 r2) (f := f + 1) ha hb
              (by simp only [Sf.size]; omega)
            rw [Sf.union_succ_T_T, ← heq] at hsf
            obtain ⟨_, hright, _, hk1⟩ := (isBST_T_iff _ _ _ _).mp hsf
            obtain ⟨_, _, hk2, _⟩ := (isBST_T_iff _ _ _ _).mp hright
            have habove : ∀ j ∈ keys (T l2 k2 v2 r2), k1 < j := by
              intro j hj
              rcases mem_keys_T.mp hj with rfl | hj | hj
              · exact hlt
              · exact hk1 j (mem_keys_T.mpr (Or.inr (Or.inl
                  (mem_keys_Sb_union_of_lt (by omega) (Or.inr hj)))))
              · exact Nat.lt_trans hlt (hr2k j hj)
            refine ⟨?_, habove⟩
            rw [Sf_above_eq_self habove] at heq
            cases r1 with
            | E => exact ⟨hlt, rfl⟩
            | T rl kr vr rr =>
              exfalso
              cases f with
              | zero => simp only [Sf.size] at hf; omega
              | succ g =>
                rw [Sf.union_succ_T_T] at heq
                injection heq with _ _ _ heq
                injection heq with _ hk _ _
                have hkr := hk2 kr (mem_keys_Sb_union_of_lt (by omega)
                  (Or.inl (mem_keys_T.mpr (Or.inl rfl))))
                omega
          · rintro ⟨⟨_, rfl⟩, habove⟩
            rw [Sf_below_eq_E habove, Sf_above_eq_self habove]
            cases f with
            | zero => simp only [Sf.size] at hf; omega
            | succ g => simp [Sf_union_E_right, Sf_union_E_left, Sb_union_E_left]
        · -- equal roots: both codes recurse on the two pairs of subtrees.
          rw [Sb_union_succ_eq]
          have hbelow : Sf.below k1 (T l2 k1 v2 r2) = l2 := by
            simp only [Sf.below, Nat.le_refl, ite_true]
            exact Sf_below_eq_self hl2k
          have habove : Sf.above k1 (T l2 k1 v2 r2) = r2 := by
            simp only [Sf.above, Nat.le_refl, ite_true]
            exact Sf_above_eq_self hr2k
          rw [hbelow, habove]
          simp only [agree, ite_true, Bool.and_eq_true, T.injEq, true_and]
          rw [ihl hl1 hl2 (by omega), ihr hr1 hr2 (by omega)]
        · -- `k1 > k2`: the buggy union has root `k2`, the correct one `k1`.
          rw [Sb_union_succ_gt f hgt]
          cases f with
          | zero => omega
          | succ g =>
            rw [Sb_union_succ_lt g hgt]
            simp only [agree, Nat.ne_of_gt hgt, Nat.not_lt_of_gt hgt, ite_false, decide_false,
              Bool.false_and]
            simp only [T.injEq]
            constructor
            · intro h; omega
            · intro h; cases h

/-- **Footprint, sound half.** On a valid input in r, the fix changes nothing. -/
theorem footprint_sound (x : Input) (hv : Valid x) (hf : Sf.size x.t1 + Sf.size x.t2 < fuel)
    (hr : agree x.t1 x.t2 = true) :
    Sb_union_7.union x.t1 x.t2 = Sf.union x.t1 x.t2 :=
  (Sb_union_eq_Sf_union_iff_agree hv.1 hv.2 hf).mpr hr

/-- **Footprint, exact half.** On a valid input outside r, the fix changes the output. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hf : Sf.size x.t1 + Sf.size x.t2 < fuel)
    (hr : agree x.t1 x.t2 = false) :
    Sb_union_7.union x.t1 x.t2 ≠ Sf.union x.t1 x.t2 := by
  intro heq
  have := (Sb_union_eq_Sf_union_iff_agree hv.1 hv.2 hf).mp heq
  rw [hr] at this
  cases this

/-- b ⊆ ¬r: on a valid member input (enough fuel) the fix changes the output, since the buggy
union is not a BST and the correct one is. -/
theorem agree_eq_false_of_member (x : Input) (hv : Valid x)
    (hf : Sf.size x.t1 + Sf.size x.t2 < fuel) (hb : member x = true) :
    agree x.t1 x.t2 = false := by
  cases hr : agree x.t1 x.t2 with
  | false => rfl
  | true =>
    exfalso
    have heq := footprint_sound x hv hf hr
    have hsb := isBST_Sb_union_eq_false_of_member hb hf
    rw [heq, Sf.isBST_union hv.1 hv.2 (by omega)] at hsb
    cases hsb

/-! ## The footprint outside b: predicate incompleteness and collateral -/

theorem Sb_find_eq_Sf_find (k : Nat) (t : Tree) : Sb_union_7.find k t = Sf.find k t := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr => simp only [Sb_union_7.find, Sf.find, ihl, ihr]

/-- Factoring lemma: P reads the buggy output only through its in-order bindings, given that both
outputs are BSTs (`UnionPost` reads `find`, which on a BST is `L_find ∘ toList`; `UnionModel`
reads `toList`). So a change of shape that keeps a BST and its bindings is invisible to P. -/
theorem P_iff_Pf_of_toList_eq (x : Input)
    (hb : isBST (Sb_union_7.union x.t1 x.t2) = true) (hf : isBST (Sf.union x.t1 x.t2) = true)
    (h : toList (Sb_union_7.union x.t1 x.t2) = toList (Sf.union x.t1 x.t2)) : P x ↔ Pf x := by
  have hfind : ∀ k, Sb_union_7.find k (Sb_union_7.union x.t1 x.t2) =
      Sf.find k (Sf.union x.t1 x.t2) := by
    intro k
    rw [Sb_find_eq_Sf_find, Sf.find_eq_L_find k hb, Sf.find_eq_L_find k hf, h]
  simp only [P, Pf, SpecSb_union_7.prop_UnionValid, SpecSf.prop_UnionValid,
    SpecSb_union_7.prop_UnionPost, SpecSf.prop_UnionPost, SpecSb_union_7.prop_UnionModel,
    SpecSf.prop_UnionModel, hb, hf, h, hfind, Sb_find_eq_Sf_find]
  exact Iff.rfl

/-- F ∖ B is not empty (collateral of the fix): on `fixSoundWitness` the fix changes the output
(outside b), but the buggy output already satisfies P; the change is only the tree's shape. -/
theorem collateral_witness :
    Valid fixSoundWitness ∧ member fixSoundWitness = false ∧
      agree fixSoundWitness.t1 fixSoundWitness.t2 = false ∧ P fixSoundWitness := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have hv : Valid fixSoundWitness := by unfold Valid; decide
  refine (P_iff_Pf_of_toList_eq fixSoundWitness (by decide) (by decide) (by decide)).mpr ?_
  exact Pf_of_valid fixSoundWitness hv (by decide)

/-- An input in B ∖ b (predicate incompleteness), the smallest: the roots separate, but after
the swap the inner call `union_ r2 l1` meets the shared key 1 at equal roots and keeps t2's value
`1` over t1's `0`, so `UnionPost` fails at key 1. -/
def incompletenessWitness : Input := ⟨T (T E 1 0 E) 2 0 E, T E 0 0 (T E 1 1 E)⟩

/-- B ∖ b is not empty: a valid input outside b where the buggy code fails P. It is in the
footprint too (`agree` is false), since P holds on the correct code. -/
theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      agree incompletenessWitness.t1 incompletenessWitness.t2 = false ∧ ¬ P incompletenessWitness := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  intro ⟨_, hpost, _⟩
  exact hpost 1 (by decide)

/-! ## b is not vacuous -/

/-- A small valid input in b: `t1`'s right subtree holds `2 ≥ 1`, the root of `t2`. -/
example : Valid ⟨T E 0 0 (T E 2 0 E), T E 1 0 E⟩ ∧ member ⟨T E 0 0 (T E 2 0 E), T E 1 0 E⟩ = true :=
  ⟨by unfold Valid; decide, by decide⟩

/-! ## Without the fuel bound: BS and FC are refuted

Both codes run `union_` with `fuel = 100000`. The witnesses below are left spines of about 10^5
nodes, so they are checked by lemmas over a symbolic spine length, never by evaluation. -/

/-- A left spine on top of `b`: keys `i + n - 1, ..., i` going down the left, all values `0`,
with `b` at the bottom. -/
def leftSpine (b : Tree) (i : Nat) : Nat → Tree
  | 0 => b
  | n + 1 => T (leftSpine b i n) (i + n) 0 E

theorem leftSpine_succ (b : Tree) (i n : Nat) :
    leftSpine b i (n + 1) = T (leftSpine b i n) (i + n) 0 E := rfl

theorem mem_keys_leftSpine {j : Nat} {b : Tree} {i : Nat} :
    ∀ {n : Nat}, j ∈ keys (leftSpine b i n) ↔ j ∈ keys b ∨ (i ≤ j ∧ j < i + n)
  | 0 => by
    simp only [leftSpine]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  | n + 1 => by
    rw [leftSpine_succ, mem_keys_T, mem_keys_leftSpine]
    constructor
    · rintro (h | (h | h) | h)
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl h
      · exact Or.inr ⟨h.1, by omega⟩
      · exact absurd h (mem_keys_E j)
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl (Or.inl h))
      · by_cases hj : j = i + n
        · exact Or.inl hj
        · exact Or.inr (Or.inl (Or.inr ⟨h1, by omega⟩))

theorem isBST_leftSpine {b : Tree} {i : Nat} (hb : isBST b = true) (hbi : ∀ j ∈ keys b, j < i) :
    ∀ {n : Nat}, isBST (leftSpine b i n) = true
  | 0 => hb
  | n + 1 => by
    rw [leftSpine_succ]
    refine (isBST_T_iff _ _ _ _).mpr ⟨isBST_leftSpine hb hbi, rfl, fun j hj => ?_,
      fun j hj => absurd hj (mem_keys_E j)⟩
    rcases mem_keys_leftSpine.mp hj with hj | hj
    · have := hbi j hj; omega
    · omega

theorem size_leftSpine (b : Tree) (i : Nat) : ∀ n, Sf.size (leftSpine b i n) = Sf.size b + n
  | 0 => rfl
  | n + 1 => by rw [leftSpine_succ]; simp only [Sf.size, size_leftSpine b i n]; omega

/-- Through a common left spine, the buggy union descends at equal roots, one unit of fuel per
level, and works on the two bottoms with the fuel that is left. -/
theorem Sb_union_leftSpine (a b : Tree) (i f : Nat) : ∀ n,
    Sb_union_7.union_ (leftSpine a i n) (leftSpine b i n) (f + n) =
      leftSpine (Sb_union_7.union_ a b f) i n
  | 0 => rfl
  | n + 1 => by
    rw [leftSpine_succ, leftSpine_succ, ← Nat.add_assoc, Sb_union_succ_eq, Sb_union_leftSpine a b i f n]
    cases f + n <;> rfl

/-- The correct union of a left spine of `n` keys `0, ..., n - 1` with `T E 0 0 E` reaches key
`0` at depth `n - 1`; with fuel below `n` it runs out there and drops key `0`. -/
theorem zero_not_mem_keys_Sf_union_leftSpine : ∀ {n f : Nat}, f < n →
    0 ∉ keys (Sf.union_ (leftSpine E 0 n) (T E 0 0 E) f)
  | _, 0, _ => by cases (leftSpine E 0 _) <;> simp [Sf.union_, keys]
  | 0, _ + 1, h => absurd h (Nat.not_lt_zero _)
  | n + 1, g + 1, h => by
    have hn : 0 < n := by omega
    rw [leftSpine_succ, Sf.union_succ_T_T]
    have hbelow : Sf.below (0 + n) (T E 0 0 E) = T E 0 0 E := by
      simp only [Sf.below, show ¬ (0 + n ≤ 0) by omega, ↓reduceIte]
    have habove : Sf.above (0 + n) (T E 0 0 E) = E := by
      simp only [Sf.above, show 0 ≤ 0 + n by omega, ↓reduceIte]
    rw [hbelow, habove, mem_keys_T]
    have hright : Sf.union_ E E g = E := by cases g <;> rfl
    rw [hright]
    rintro (h0 | h0 | h0)
    · omega
    · exact zero_not_mem_keys_Sf_union_leftSpine (by omega) h0
    · exact mem_keys_E 0 h0

/-- Every value of the tree is `0`. -/
def allZero : Tree → Bool
  | E => true
  | T l _ v r => decide (v = 0) && allZero l && allZero r

theorem allZero_leftSpine {b : Tree} {i : Nat} (hb : allZero b = true) :
    ∀ {n : Nat}, allZero (leftSpine b i n) = true
  | 0 => hb
  | n + 1 => by
    rw [leftSpine_succ]
    simp only [allZero, allZero_leftSpine hb, decide_true, Bool.and_self]

/-- On a BST whose values are all `0`, `find` is `some 0` exactly on the keys. -/
theorem find_of_allZero (k : Nat) {t : Tree} (hb : isBST t = true) (hz : allZero t = true) :
    Sf.find k t = if k ∈ keys t then some 0 else none := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr =>
    obtain ⟨hl, hr, hlk, hrk⟩ := (isBST_T_iff _ _ _ _).mp hb
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨⟨rfl, hzl⟩, hzr⟩ := hz
    simp only [Sf.find, ihl hl hzl, ihr hr hzr]
    by_cases h1 : k < k'
    · have hiff : k ∈ keys (T l k' 0 r) ↔ k ∈ keys l := by
        rw [mem_keys_T]
        have := fun h => Nat.lt_asymm h1 (hrk k h)
        constructor
        · rintro (h | h | h)
          · omega
          · exact h
          · exact absurd h this
        · exact fun h => Or.inr (Or.inl h)
      simp only [h1, ↓reduceIte, hiff]
    · by_cases h2 : k' < k
      · have hiff : k ∈ keys (T l k' 0 r) ↔ k ∈ keys r := by
          rw [mem_keys_T]
          have := fun h => Nat.lt_asymm h2 (hlk k h)
          constructor
          · rintro (h | h | h)
            · omega
            · exact absurd h this
            · exact h
          · exact fun h => Or.inr (Or.inr h)
        simp only [h1, h2, ↓reduceIte, hiff]
      · have hk : k = k' := by omega
        subst hk
        simp [mem_keys_T]

/-- P on the buggy code from its lookups: if the buggy output is a BST whose lookups are the
left-biased union of the inputs' lookups, all three properties hold. -/
theorem P_of_find_eq (x : Input) (hv : Valid x)
    (hbst : isBST (Sb_union_7.union x.t1 x.t2) = true)
    (hfind : ∀ k, Sf.find k (Sb_union_7.union x.t1 x.t2) = (Sf.find k x.t1).or (Sf.find k x.t2)) :
    P x := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simp [Holds, SpecSb_union_7.prop_UnionValid, implies, hv.1, hv.2, hbst]
  · simp only [Holds, SpecSb_union_7.prop_UnionPost, implies, hv.1, ite_true,
      Sb_find_eq_Sf_find, hfind]
    cases Sf.find k x.t1 <;> cases Sf.find k x.t2 <;> simp [eqb]
  · have hmodel : toList (Sb_union_7.union x.t1 x.t2) =
        L_sort (L_unionBy (fun x _ => x) (toList x.t1) (toList x.t2)) := by
      apply eq_of_sorted_of_L_find_eq (sorted_toList hbst) (sorted_L_sort _)
      intro k
      rw [← Sf.find_eq_L_find k hbst, hfind, L_find_L_sort, L_find_L_unionBy_left,
        Sf.find_eq_L_find k hv.1, Sf.find_eq_L_find k hv.2]
    simp [Holds, SpecSb_union_7.prop_UnionModel, implies, hv.1, hv.2, hmodel, eqb]

theorem ite_or_ite (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then some 0 else none).or (if q then some 0 else none) : Option Nat) =
      if p ∨ q then some 0 else none := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The BS witness without the fuel bound. `t1 = T (T E 0 0 E) 1 0 r` and
`t2 = T l' 100001 0 E`, where `r` is a left spine of the keys `2..100000` and `l'` the same spine
on top of `T E 0 0 E`. The roots cross (`1 < 100001` and `l'` holds `0 ≤ 1`). The buggy union
puts `union_ r l'` right of `1`; that call descends the common spine with the 99999 units of fuel
left, reaches the bottom pair `(E, T E 0 0 E)` with no fuel, and drops key `0`. Key `0` is
also in `t1` (with the same value), so the output is a BST with the right bindings. -/
def bugSoundFuelWitness : Input :=
  ⟨T (T E 0 0 E) 1 0 (leftSpine E 2 99999), T (leftSpine (T E 0 0 E) 2 99999) 100001 0 E⟩

/-- **BS without the fuel bound (REFUTED).** A valid member input (total size 200002, beyond the
fuel) where the buggy code satisfies P. -/
theorem bug_sound_refuted_without_fuel_bound :
    Valid bugSoundFuelWitness ∧ member bugSoundFuelWitness = true ∧ P bugSoundFuelWitness ∧
      fuel ≤ Sf.size bugSoundFuelWitness.t1 + Sf.size bugSoundFuelWitness.t2 := by
  have hl : isBST (T E 0 0 E) = true := rfl
  have hr : isBST (leftSpine E 2 99999) = true :=
    isBST_leftSpine rfl (fun j hj => absurd hj (mem_keys_E j))
  have hl' : isBST (leftSpine (T E 0 0 E) 2 99999) = true :=
    isBST_leftSpine hl (fun j hj => by
      rcases mem_keys_T.mp hj with h | h | h
      · omega
      · exact absurd h (mem_keys_E j)
      · exact absurd h (mem_keys_E j))
  have h1 : isBST bugSoundFuelWitness.t1 = true := by
    refine (isBST_T_iff _ _ _ _).mpr ⟨hl, hr, fun j hj => ?_, fun j hj => ?_⟩
    · rcases mem_keys_T.mp hj with h | h | h
      · omega
      · exact absurd h (mem_keys_E j)
      · exact absurd h (mem_keys_E j)
    · rcases mem_keys_leftSpine.mp hj with h | h
      · exact absurd h (mem_keys_E j)
      · omega
  have h2 : isBST bugSoundFuelWitness.t2 = true := by
    refine (isBST_T_iff _ _ _ _).mpr ⟨hl', rfl, fun j hj => ?_,
      fun j hj => absurd hj (mem_keys_E j)⟩
    rcases mem_keys_leftSpine.mp hj with h | h
    · rcases mem_keys_T.mp h with h | h | h
      · omega
      · exact absurd h (mem_keys_E j)
      · exact absurd h (mem_keys_E j)
    · omega
  have hv : Valid bugSoundFuelWitness := ⟨h1, h2⟩
  -- The buggy output: `T (T E 0 0 E) 1 0 (T r 100001 0 E)`.
  have hout : Sb_union_7.union bugSoundFuelWitness.t1 bugSoundFuelWitness.t2 =
      T (T E 0 0 E) 1 0 (T (leftSpine E 2 99999) 100001 0 E) := by
    have hspine := Sb_union_leftSpine E (T E 0 0 E) 2 0 99999
    rw [Nat.zero_add] at hspine
    show Sb_union_7.union_ (T (T E 0 0 E) 1 0 (leftSpine E 2 99999))
      (T (leftSpine (T E 0 0 E) 2 99999) 100001 0 E) (99999 + 1) = _
    rw [Sb_union_succ_lt 99999 (by decide : 1 < 100001), hspine]
    rfl
  have hmem : ∀ k, k ∈ keys (T (T E 0 0 E) 1 0 (T (leftSpine E 2 99999) 100001 0 E)) ↔
      k ∈ keys bugSoundFuelWitness.t1 ∨ k ∈ keys bugSoundFuelWitness.t2 := by
    intro k
    have := mem_keys_E k
    simp only [bugSoundFuelWitness, mem_keys_T, mem_keys_leftSpine, this, false_or, or_false]
    omega
  have hbst : isBST (Sb_union_7.union bugSoundFuelWitness.t1 bugSoundFuelWitness.t2) = true := by
    rw [hout]
    refine (isBST_T_iff _ _ _ _).mpr ⟨hl, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · refine (isBST_T_iff _ _ _ _).mpr ⟨hr, rfl, fun j hj => ?_,
        fun j hj => absurd hj (mem_keys_E j)⟩
      rcases mem_keys_leftSpine.mp hj with h | h
      · exact absurd h (mem_keys_E j)
      · omega
    · rcases mem_keys_T.mp hj with h | h | h
      · omega
      · exact absurd h (mem_keys_E j)
      · exact absurd h (mem_keys_E j)
    · rcases mem_keys_T.mp hj with h | h | h
      · omega
      · rcases mem_keys_leftSpine.mp h with h | h
        · exact absurd h (mem_keys_E j)
        · omega
      · exact absurd h (mem_keys_E j)
  have hzr : allZero (leftSpine E 2 99999) = true := allZero_leftSpine rfl
  have hzl' : allZero (leftSpine (T E 0 0 E) 2 99999) = true := allZero_leftSpine rfl
  have hz1 : allZero bugSoundFuelWitness.t1 = true := by
    simp only [bugSoundFuelWitness, allZero, hzr, decide_true, Bool.and_self]
  have hz2 : allZero bugSoundFuelWitness.t2 = true := by
    simp only [bugSoundFuelWitness, allZero, hzl', decide_true, Bool.and_self]
  have hzout : allZero (Sb_union_7.union bugSoundFuelWitness.t1 bugSoundFuelWitness.t2) = true := by
    rw [hout]; simp only [allZero, hzr, decide_true, Bool.and_self]
  refine ⟨hv, ?_, P_of_find_eq _ hv hbst (fun k => ?_), ?_⟩
  · have h0 : hasKeyLe 1 (leftSpine (T E 0 0 E) 2 99999) = true := by
      simp only [hasKeyLe, List.any_eq_true, decide_eq_true_eq]
      exact ⟨0, mem_keys_leftSpine.mpr (Or.inl (mem_keys_T.mpr (Or.inl rfl))), by decide⟩
    simp only [member, bugSoundFuelWitness, rootsCross, h0, Bool.true_or, Bool.and_true,
      Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (by decide)
  · rw [find_of_allZero k hbst hzout, find_of_allZero k h1 hz1, find_of_allZero k h2 hz2, ite_or_ite]
    rw [hout]
    by_cases hk : k ∈ keys bugSoundFuelWitness.t1 ∨ k ∈ keys bugSoundFuelWitness.t2
    · simp only [hk, (hmem k).mpr hk, ↓reduceIte]
    · have hk' : k ∉ keys (T (T E 0 0 E) 1 0 (T (leftSpine E 2 99999) 100001 0 E)) :=
        fun h => hk ((hmem k).mp h)
      simp only [hk, hk', ↓reduceIte]
  · simp only [bugSoundFuelWitness, Sf.size, size_leftSpine]
    decide

/-- The FC witness without the fuel bound: `t1` is a left spine of the keys `0..100000`,
`t2 = T E 0 0 E`. The roots cross (`0 < 100000` and `t1`'s left subtree holds `0`). The correct
union descends `t1`'s spine with `t2` below every root, reaches key `0` at depth 100000 with no
fuel left, and drops it. -/
def fixCorrectFuelWitness : Input := ⟨leftSpine E 0 100001, T E 0 0 E⟩

/-- **FC without the fuel bound (REFUTED).** A valid member input (left tree of size 100001,
beyond the fuel) where the correct code fails P: `UnionPost` fails at key `0`. -/
theorem fix_correct_refuted_without_fuel_bound :
    Valid fixCorrectFuelWitness ∧ member fixCorrectFuelWitness = true ∧
      ¬ Pf fixCorrectFuelWitness ∧ fuel ≤ Sf.size fixCorrectFuelWitness.t1 := by
  have h1 : isBST fixCorrectFuelWitness.t1 = true :=
    isBST_leftSpine rfl (fun j hj => absurd hj (mem_keys_E j))
  have hv : Valid fixCorrectFuelWitness := ⟨h1, rfl⟩
  refine ⟨hv, ?_, ?_, ?_⟩
  · have h0 : hasKeyLe 0 (leftSpine E 0 100000) = true := by
      simp only [hasKeyLe, List.any_eq_true, decide_eq_true_eq]
      exact ⟨0, mem_keys_leftSpine.mpr (Or.inr (by decide)), Nat.le_refl 0⟩
    simp only [member, fixCorrectFuelWitness, Bool.or_eq_true]
    right
    rw [show (100001 : Nat) = 100000 + 1 from rfl, leftSpine_succ]
    simp only [rootsCross, h0, Bool.true_or, Bool.and_true, decide_eq_true_eq]
    decide
  · intro ⟨_, hpost, _⟩
    apply hpost 0
    have hlost : Sf.find 0 (Sf.union fixCorrectFuelWitness.t1 fixCorrectFuelWitness.t2) = none :=
      Sf.find_eq_none_of_not_mem_keys
        (zero_not_mem_keys_Sf_union_leftSpine (n := 100001) (f := fuel) (by decide))
    have hfind : Sf.find 0 fixCorrectFuelWitness.t1 = some 0 := by
      have h0 : 0 ∈ keys (leftSpine E 0 100001) :=
        mem_keys_leftSpine.mpr (Or.inr (by decide : 0 ≤ 0 ∧ 0 < 0 + 100001))
      rw [find_of_allZero 0 h1 (allZero_leftSpine rfl)]
      simp only [fixCorrectFuelWitness, h0, ↓reduceIte]
    simp only [SpecSf.prop_UnionPost, implies, h1, ite_true, hlost, hfind]
    rfl
  · simp only [fixCorrectFuelWitness, size_leftSpine]
    decide

end BST.Claims.union_7
