import EtnaLean.BST.Claims.union_6.Pred
import EtnaLean.BST.Lib.Sf
/-!
# BST/union_6: bug soundness, fix correctness and fix soundness

S = `union x.t1 x.t2` (`union_ x.t1 x.t2 fuel`, `fuel = 100000`). The buggy union of two
non-empty trees is `T l1 k1 v1 (T (union_ r1 l2 f) k2 v2 r2)`: it concatenates the in-order
bindings of the two trees (while the fuel lasts), so its output is a BST exactly when every key
of `t1` is below every key of `t2`, which is `¬ member`.

The union recursion spends one unit of fuel per level, and both unions recurse at most
`size t1` levels, so the claims assume `Sf.size x.t1 < fuel` (RESTRICTED). Without that
hypothesis bug soundness and fix correctness are refuted (`bug_soundness_refuted_without_fuel`,
`fix_correctness_refuted_without_fuel`), by spine-shaped witnesses with more than `fuel` nodes.

Fix soundness `Sb = Sf` is refuted (`fix_soundness_refuted`). It is quantified twice: by the
projection α = `toList` (`fix_soundness_toList`, with the factoring lemma `PU_congr_toList`),
and by the exact footprint `Agree` (`footprint_sound`, `footprint_exact`).
-/

namespace BST.Claims.union_6
open BST Tree BST.SpecLib Etna

/-! ## Sorted bindings and the BST invariant -/

/-- `sorted` of an append: both parts sorted, and every key of the first below every key of
the second. -/
theorem sorted_append_iff {a b : AList} :
    sorted (a ++ b) = true ↔
      sorted a = true ∧ sorted b = true ∧ ∀ p ∈ a, ∀ q ∈ b, p.1 < q.1 := by
  constructor
  · intro h
    induction a with
    | nil => exact ⟨rfl, h, by simp⟩
    | cons p a ih =>
      rw [List.cons_append, sorted_cons_iff] at h
      obtain ⟨ha, hb, hab⟩ := ih h.1
      refine ⟨(sorted_cons_iff _ _).mpr ⟨ha, fun q hq => h.2 q (List.mem_append_left _ hq)⟩,
        hb, ?_⟩
      intro p' hp' q hq
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact h.2 q (List.mem_append_right _ hq)
      · exact hab p' hp' q hq
  · rintro ⟨ha, hb, hab⟩
    exact sorted_append ha hb hab

/-- A tree is a BST exactly when its in-order bindings are sorted (so `isBST` reads a tree only
through `toList`). -/
theorem isBST_iff_sorted_toList (t : Tree) : isBST t = true ↔ sorted (toList t) = true := by
  refine ⟨sorted_toList, fun h => ?_⟩
  induction t with
  | E => rfl
  | T l k v r ihl ihr =>
    simp only [toList, List.append_assoc, List.singleton_append] at h
    obtain ⟨hl, hkr, hcross⟩ := sorted_append_iff.mp h
    obtain ⟨hr, hk⟩ := (sorted_cons_iff _ _).mp hkr
    refine (isBST_T_iff l k v r).mpr ⟨ihl hl, ihr hr, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨w, hw⟩ := (mem_keys_iff_exists_mem_toList x l).mp hx
      exact hcross (x, w) hw (k, v) (List.mem_cons_self ..)
    · obtain ⟨w, hw⟩ := (mem_keys_iff_exists_mem_toList x r).mp hx
      exact hk (x, w) hw

/-! ## The blind predicate -/

theorem keysSeparated_iff (t1 t2 : Tree) :
    keysSeparated t1 t2 = true ↔ ∀ a ∈ keys t1, ∀ c ∈ keys t2, a < c := by
  simp [keysSeparated, all_eq_true]

/-- A non-member has every key of `t1` below every key of `t2`. -/
theorem separated_of_not_member {x : Input} (h : member x = false) :
    ∀ a ∈ keys x.t1, ∀ c ∈ keys x.t2, a < c := by
  rw [← keysSeparated_iff]
  simpa [member] using h

/-- A member does not have every key of `t1` below every key of `t2`. -/
theorem not_separated_of_member {x : Input} (h : member x = true) :
    ¬ ∀ a ∈ keys x.t1, ∀ c ∈ keys x.t2, a < c := by
  rw [← keysSeparated_iff]
  intro hs
  simp [member, hs] at h

/-! ## P as a property of the union's output -/

/-- The lookups of the buggy code are those of the correct code (the same text). -/
theorem Sb_find_eq_Sf_find (k : Nat) (t : Tree) : Sb_union_6.find k t = Sf.find k t := by
  induction t with
  | E => rfl
  | T l k' v r ihl ihr => simp only [Sb_union_6.find, Sf.find, ihl, ihr]

/-- UnionValid, UnionPost (every key) and UnionModel of the inputs `t1`, `t2`, with the union's
output `u` as a parameter. `P` and `Pf` are this predicate at the buggy and the correct output. -/
def PU (t1 t2 u : Tree) : Prop :=
  Holds ((isBST t1 && isBST t2) -=> isBST u) ∧
    (∀ k, Holds (isBST t1 -=>
      (match Sf.find k t1 with
       | some rhs => Sf.find k u ==? some rhs
       | none =>
         match Sf.find k t2 with
         | some rhs => Sf.find k u ==? some rhs
         | none => Sf.find k u ==? none))) ∧
    Holds ((isBST t1 && isBST t2) -=>
      (toList u ==? L_sort (L_unionBy (fun x _ => x) (toList t1) (toList t2))))

theorem P_iff_PU (x : Input) : P x ↔ PU x.t1 x.t2 (Sb_union_6.union x.t1 x.t2) := by
  simp only [P, PU, SpecSb_union_6.prop_UnionValid, SpecSb_union_6.prop_UnionPost,
    SpecSb_union_6.prop_UnionModel, Sb_find_eq_Sf_find]
  exact Iff.rfl

theorem Pf_iff_PU (x : Input) : Pf x ↔ PU x.t1 x.t2 (Sf.union x.t1 x.t2) := Iff.rfl

/-- P holds at an output that is a BST and has the left-biased lookups of the two inputs. -/
theorem PU_of_sem {t1 t2 u : Tree} (h1 : isBST t1 = true) (h2 : isBST t2 = true)
    (hu : isBST u = true)
    (hfind : ∀ k, L_find k (toList u) = (L_find k (toList t1)).or (L_find k (toList t2))) :
    PU t1 t2 u := by
  have hmodel : toList u = L_sort (L_unionBy (fun x _ => x) (toList t1) (toList t2)) :=
    eq_of_sorted_of_L_find_eq (sorted_toList hu) (sorted_L_sort _) (fun k => by
      rw [hfind, L_find_L_sort, L_find_L_unionBy_left])
  refine ⟨?_, fun k => ?_, ?_⟩
  · simp [Holds, implies, h1, h2, hu]
  · have hk := hfind k
    rw [← Sf.find_eq_L_find k hu, ← Sf.find_eq_L_find k h1, ← Sf.find_eq_L_find k h2] at hk
    simp only [Holds, implies, h1, ite_true, hk]
    cases Sf.find k t1 <;> cases Sf.find k t2 <;> simp [eqb]
  · simp [Holds, implies, h1, h2, hmodel, eqb]

/-- **Factoring lemma.** On valid inputs, P reads the union's output only through `toList`:
outputs with the same in-order bindings satisfy P together. -/
theorem PU_congr_toList {t1 t2 u u' : Tree} (h1 : isBST t1 = true) (h2 : isBST t2 = true)
    (h : toList u = toList u') : PU t1 t2 u ↔ PU t1 t2 u' := by
  have hb : isBST u = isBST u' :=
    Bool.eq_iff_iff.mpr (by rw [isBST_iff_sorted_toList, isBST_iff_sorted_toList, h])
  cases hu' : isBST u'
  · have hu : isBST u = false := hb.trans hu'
    simp [PU, Holds, implies, h1, h2, hu, hu']
  · have hu : isBST u = true := hb.trans hu'
    have hf : ∀ k, Sf.find k u = Sf.find k u' := fun k => by
      rw [Sf.find_eq_L_find k hu, Sf.find_eq_L_find k hu', h]
    simp only [PU, hf, h, hb]

/-! ## The buggy union -/

theorem Sb_union_eq (a b : Tree) : Sb_union_6.union a b = Sb_union_6.union_ a b fuel := rfl

theorem Sb_union_E_left (b : Tree) (f : Nat) : Sb_union_6.union_ E b (f + 1) = b := rfl

theorem Sb_union_E_right (a : Tree) (f : Nat) : Sb_union_6.union_ a E (f + 1) = a := by
  cases a <;> rfl

theorem Sb_union_succ_T_T (l : Tree) (k v : Nat) (r l' : Tree) (k' v' : Nat) (r' : Tree)
    (f : Nat) :
    Sb_union_6.union_ (T l k v r) (T l' k' v' r') (f + 1) =
      T l k v (T (Sb_union_6.union_ r l' f) k' v' r') := rfl

/-- With enough fuel, the buggy union's in-order bindings are those of `a` followed by those
of `b`. -/
theorem toList_Sb_union_ {a b : Tree} {f : Nat} (hf : Sf.size a < f) :
    toList (Sb_union_6.union_ a b f) = toList a ++ toList b := by
  induction a generalizing b f with
  | E =>
    cases f with
    | zero => exact absurd hf (Nat.lt_irrefl 0)
    | succ f => rfl
  | T l k v r _ ihr =>
    cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      cases b with
      | E => simp [Sb_union_E_right, toList]
      | T l' k' v' r' =>
        simp only [Sf.size] at hf
        simp only [Sb_union_succ_T_T, toList, ihr (b := l') (f := f) (by omega),
          List.append_assoc, List.cons_append, List.nil_append]

/-- With enough fuel, a buggy union that is a BST has every key of `a` below every key of `b`. -/
theorem keys_lt_of_isBST_Sb_union_ {a b : Tree} {f : Nat} (hf : Sf.size a < f)
    (hu : isBST (Sb_union_6.union_ a b f) = true) : ∀ x ∈ keys a, ∀ y ∈ keys b, x < y := by
  rw [isBST_iff_sorted_toList, toList_Sb_union_ hf] at hu
  obtain ⟨-, -, hcross⟩ := sorted_append_iff.mp hu
  intro x hx y hy
  obtain ⟨w, hw⟩ := (mem_keys_iff_exists_mem_toList x a).mp hx
  obtain ⟨w', hw'⟩ := (mem_keys_iff_exists_mem_toList y b).mp hy
  exact hcross (x, w) hw (y, w') hw'

/-! ## Bug soundness -/

/-- **Bug soundness** (RESTRICTED to `size t1 < fuel`): on every valid member the buggy union's
output is not a BST, so UnionValid fails and P fails. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true)
    (hf : Sf.size x.t1 < fuel) : ¬ P x := by
  intro hP
  have hbst : isBST (Sb_union_6.union x.t1 x.t2) = false := by
    cases h : isBST (Sb_union_6.union x.t1 x.t2)
    · rfl
    · rw [Sb_union_eq] at h
      exact absurd (keys_lt_of_isBST_Sb_union_ hf h) (not_separated_of_member hm)
  apply hP.1
  simp [SpecSb_union_6.prop_UnionValid, implies, hv.1, hv.2, hbst]

/-! ## Fix correctness -/

/-- **Fix correctness** (RESTRICTED to `size t1 < fuel`): the correct union satisfies P on every
valid input, members included (`BST.SpecSf.prop_Union*_valid`). -/
theorem fix_correctness (x : Input) (hv : Valid x) (_hm : member x = true)
    (hf : Sf.size x.t1 < fuel) : Pf x := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [SpecSf.prop_UnionValid_valid hv.1 hv.2 hf]; simp [Holds]
  · rw [SpecSf.prop_UnionPost_valid hv.1 hv.2 hf k]; simp [Holds]
  · rw [SpecSf.prop_UnionModel_valid hv.1 hv.2 hf]; simp [Holds]

/-! ## Fix soundness: refuted -/

/-- The smallest valid non-member on which the two unions differ: `t1 = {0, 1}` as a right
spine, `t2 = {2}`. -/
def fsWitness : Input := ⟨T E 0 0 (T E 1 0 E), T E 2 0 E⟩

/-- **Fix soundness is REFUTED**: on `fsWitness` (keys separated, so not a member) the buggy
union `T E 0 0 (T (T E 1 0 E) 2 0 E)` and the correct union `T E 0 0 (T E 1 0 (T E 2 0 E))`
differ in shape (they have the same bindings). -/
theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_union_6.union fsWitness.t1 fsWitness.t2 ≠ Sf.union fsWitness.t1 fsWitness.t2 :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩

/-! ## Fix soundness quantified by the projection α = `toList` -/

/-- **Fix soundness under α = `toList`** (RESTRICTED to `size t1 < fuel`): on every valid
non-member the two unions have the same in-order bindings. -/
theorem fix_soundness_toList (x : Input) (hv : Valid x) (hm : member x = false)
    (hf : Sf.size x.t1 < fuel) :
    toList (Sb_union_6.union x.t1 x.t2) = toList (Sf.union x.t1 x.t2) := by
  have hsep := separated_of_not_member hm
  rw [Sb_union_eq, toList_Sb_union_ hf, Sf.toList_union hv.1 hv.2 hf]
  apply eq_of_sorted_of_L_find_eq _ (sorted_L_sort _)
  · intro k
    rw [L_find_append, L_find_L_sort, L_find_L_unionBy_left]
  · exact sorted_append (sorted_toList hv.1) (sorted_toList hv.2) (fun p hp q hq =>
      hsep _ (mem_keys_of_mem_toList hp) _ (mem_keys_of_mem_toList hq))

/-- With the factoring lemma: on every valid non-member (and enough fuel), P on the buggy code
and P on the correct code agree. -/
theorem fix_soundness_P (x : Input) (hv : Valid x) (hm : member x = false)
    (hf : Sf.size x.t1 < fuel) : P x ↔ Pf x := by
  rw [P_iff_PU, Pf_iff_PU]
  exact PU_congr_toList hv.1 hv.2 (fix_soundness_toList x hv hm hf)

/-! ## Fix soundness quantified by the exact footprint `Agree` -/

/-- The footprint: the two unions agree exactly when one tree is empty, or `t1`'s root has no
right subtree and every key of `t2` is above that root. -/
def Agree : Tree → Tree → Prop
  | E, _ => True
  | T _ _ _ _, E => True
  | T _ k1 _ r1, T l2 k2 v2 r2 => r1 = E ∧ ∀ y ∈ keys (T l2 k2 v2 r2), k1 < y

theorem Sf_union_E_left (b : Tree) (f : Nat) : Sf.union_ E b (f + 1) = b := rfl

theorem Sf_union_E_right (a : Tree) (f : Nat) : Sf.union_ a E (f + 1) = a := by
  cases a <;> rfl

/-- `below k` of a tree whose keys are all above `k` is empty. -/
theorem below_eq_E_of_forall_lt {k : Nat} {t : Tree} (h : ∀ y ∈ keys t, k < y) :
    Sf.below k t = E := by
  induction t with
  | E => rfl
  | T l k' v r ihl _ =>
    have hk : k ≤ k' := Nat.le_of_lt (h k' (mem_keys_T.mpr (Or.inl rfl)))
    simp only [Sf.below, hk, ite_true]
    exact ihl (fun y hy => h y (mem_keys_T.mpr (Or.inr (Or.inl hy))))

/-- `above k` of a tree whose keys are all above `k` is the tree. -/
theorem above_eq_self_of_forall_lt {k : Nat} {t : Tree} (h : ∀ y ∈ keys t, k < y) :
    Sf.above k t = t := by
  induction t with
  | E => rfl
  | T l k' v r ihl _ =>
    have hk : ¬ k' ≤ k := Nat.not_le_of_lt (h k' (mem_keys_T.mpr (Or.inl rfl)))
    simp only [Sf.above, hk, ite_false]
    rw [ihl (fun y hy => h y (mem_keys_T.mpr (Or.inr (Or.inl hy))))]

/-- With enough fuel, on BSTs, the buggy and the correct `union_` agree exactly on `Agree`. -/
theorem Sb_union_eq_Sf_union_iff {a b : Tree} {f : Nat} (ha : isBST a = true)
    (hb : isBST b = true) (hf : Sf.size a < f) :
    Sb_union_6.union_ a b f = Sf.union_ a b f ↔ Agree a b := by
  cases f with
  | zero => exact absurd hf (Nat.not_lt_zero _)
  | succ f =>
    cases a with
    | E => simp [Agree, Sb_union_E_left, Sf_union_E_left]
    | T l1 k1 v1 r1 =>
      cases b with
      | E => simp [Agree, Sb_union_E_right, Sf_union_E_right]
      | T l2 k2 v2 r2 =>
        have hf' := hf
        simp only [Sf.size] at hf'
        rw [Sb_union_succ_T_T, Sf.union_succ_T_T]
        simp only [Agree]
        constructor
        · intro heq
          -- The correct output is a BST, so the buggy one is, so the keys are separated.
          have hbst : isBST (Sb_union_6.union_ (T l1 k1 v1 r1) (T l2 k2 v2 r2) (f + 1)) = true := by
            rw [Sb_union_succ_T_T, heq, ← Sf.union_succ_T_T]
            exact Sf.isBST_union_ ha hb hf
          have hsep := keys_lt_of_isBST_Sb_union_ hf hbst
          have hk1 : ∀ y ∈ keys (T l2 k2 v2 r2), k1 < y := hsep k1 (mem_keys_T.mpr (Or.inl rfl))
          refine ⟨?_, hk1⟩
          rw [above_eq_self_of_forall_lt hk1] at heq
          injection heq with _ _ _ hr
          cases r1 with
          | E => rfl
          | T rl kr vr rr =>
            cases f with
            | zero => simp only [Sf.size] at hf'; omega
            | succ f =>
              rw [Sf.union_succ_T_T] at hr
              injection hr with _ hk _ _
              have := hsep kr (mem_keys_T.mpr (Or.inr (Or.inr (mem_keys_T.mpr (Or.inl rfl)))))
                k2 (mem_keys_T.mpr (Or.inl rfl))
              omega
        · rintro ⟨rfl, hk1⟩
          rw [below_eq_E_of_forall_lt hk1, above_eq_self_of_forall_lt hk1]
          cases f with
          | zero => simp only [Sf.size] at hf'; omega
          | succ f => rw [Sb_union_E_left, Sf_union_E_right, Sf_union_E_left]

/-- **Footprint, sound half** (RESTRICTED to `size t1 < fuel`): on `Agree` the two unions are
equal. -/
theorem footprint_sound (x : Input) (hv : Valid x) (hf : Sf.size x.t1 < fuel)
    (hr : Agree x.t1 x.t2) : Sb_union_6.union x.t1 x.t2 = Sf.union x.t1 x.t2 :=
  (Sb_union_eq_Sf_union_iff hv.1 hv.2 hf).mpr hr

/-- **Footprint, exact half** (RESTRICTED to `size t1 < fuel`): off `Agree` the two unions
differ. -/
theorem footprint_exact (x : Input) (hv : Valid x) (hf : Sf.size x.t1 < fuel)
    (hr : ¬ Agree x.t1 x.t2) : Sb_union_6.union x.t1 x.t2 ≠ Sf.union x.t1 x.t2 :=
  fun h => hr ((Sb_union_eq_Sf_union_iff hv.1 hv.2 hf).mp h)

/-- b ⊆ ¬Agree: every valid member changes (it fails P on the buggy code and satisfies it on the
correct code). -/
theorem not_agree_of_member (x : Input) (hv : Valid x) (hm : member x = true)
    (hf : Sf.size x.t1 < fuel) : ¬ Agree x.t1 x.t2 := fun hr => by
  apply bug_soundness x hv hm hf
  rw [P_iff_PU, footprint_sound x hv hf hr, ← Pf_iff_PU]
  exact fix_correctness x hv hm hf

/-- ¬Agree ⊄ b: `fsWitness` changes but is not a member (the fix changes the shape outside the
bug, invisibly to P). -/
theorem not_agree_not_member : Valid fsWitness ∧ ¬ Agree fsWitness.t1 fsWitness.t2 ∧
    member fsWitness = false :=
  ⟨fix_soundness_refuted.1, by simp [fsWitness, Agree], fix_soundness_refuted.2.1⟩

/-! ## Without the fuel hypothesis: bug soundness and fix correctness are refuted

The witnesses are spines with more than `fuel` nodes, so they are checked by induction on the
spine length, not by `decide`. -/

/-- The bindings `(s, 0), …, (s + n - 1, 0)`. -/
def rangeBindings (s n : Nat) : AList := (List.range' s n).map (fun k => (k, 0))

theorem rangeBindings_succ (s n : Nat) :
    rangeBindings s (n + 1) = (s, 0) :: rangeBindings (s + 1) n := by
  simp [rangeBindings, List.range'_succ]

theorem rangeBindings_append (s m n : Nat) :
    rangeBindings s m ++ rangeBindings (s + m) n = rangeBindings s (m + n) := by
  simp only [rangeBindings, ← List.map_append, List.range'_append_1]

theorem rangeBindings_concat (s n : Nat) :
    rangeBindings s (n + 1) = rangeBindings s n ++ [(s + n, 0)] := by
  rw [← rangeBindings_append s n 1]; rfl

theorem mem_rangeBindings {p : Nat × Nat} {s n : Nat} :
    p ∈ rangeBindings s n ↔ p.2 = 0 ∧ s ≤ p.1 ∧ p.1 < s + n := by
  obtain ⟨k, v⟩ := p
  simp only [rangeBindings, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨rfl, ha⟩
  · rintro ⟨rfl, hk⟩; exact ⟨k, hk, rfl, rfl⟩

theorem sorted_rangeBindings (s n : Nat) : sorted (rangeBindings s n) = true := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [rangeBindings_succ, sorted_cons_iff]
    exact ⟨ih (s + 1), fun q hq => by have := (mem_rangeBindings.mp hq).2.1; simp only; omega⟩

theorem L_find_rangeBindings (k s n : Nat) :
    L_find k (rangeBindings s n) = if s ≤ k ∧ k < s + n then some 0 else none := by
  induction n generalizing s with
  | zero =>
    split
    · next h => exact absurd h.2 (by omega)
    · rfl
  | succ n ih =>
    rw [rangeBindings_succ, L_find_cons, ih]
    repeat' split
    all_goals first | rfl | omega

/-- The right spine with keys `s, s+1, …, s+n-1` (values 0), rooted at `s`. -/
def rspine : Nat → Nat → Tree
  | _, 0 => E
  | s, n + 1 => T E s 0 (rspine (s + 1) n)

/-- The left spine with keys `s, …, s+n-1` (values 0), rooted at `s+n-1`. -/
def lspine (s : Nat) : Nat → Tree
  | 0 => E
  | n + 1 => T (lspine s n) (s + n) 0 E

theorem toList_rspine (s n : Nat) : toList (rspine s n) = rangeBindings s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [rspine, toList, ih, rangeBindings_succ]

theorem toList_lspine (s n : Nat) : toList (lspine s n) = rangeBindings s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lspine, toList, ih, rangeBindings_concat]

theorem isBST_rspine (s n : Nat) : isBST (rspine s n) = true := by
  rw [isBST_iff_sorted_toList, toList_rspine]; exact sorted_rangeBindings s n

theorem isBST_lspine (s n : Nat) : isBST (lspine s n) = true := by
  rw [isBST_iff_sorted_toList, toList_lspine]; exact sorted_rangeBindings s n

theorem mem_keys_spine {k s n : Nat} {t : Tree} (ht : toList t = rangeBindings s n)
    (hk : s ≤ k ∧ k < s + n) : k ∈ keys t :=
  (mem_keys_iff_exists_mem_toList k t).mpr ⟨0, ht ▸ mem_rangeBindings.mpr ⟨rfl, hk⟩⟩

/-- The buggy union of `rspine s (d+1)` and `lspine s' d` at fuel `d`: it keeps the first `d`
nodes of each spine and drops the last node of the right spine. -/
def spineUnion (s s' : Nat) : Nat → Tree
  | 0 => E
  | d + 1 => T E s 0 (T (spineUnion (s + 1) s' d) (s' + d) 0 E)

theorem Sb_union_spines (s s' d : Nat) :
    Sb_union_6.union_ (rspine s (d + 1)) (lspine s' d) d = spineUnion s s' d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    show T E s 0 (T (Sb_union_6.union_ (rspine (s + 1) (d + 1)) (lspine s' d) d) (s' + d) 0 E) = _
    rw [ih]; rfl

theorem toList_spineUnion (s s' d : Nat) :
    toList (spineUnion s s' d) = rangeBindings s d ++ rangeBindings s' d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    simp only [spineUnion, toList, ih, rangeBindings_succ s d, rangeBindings_concat s' d,
      List.nil_append, List.append_nil, List.append_assoc, List.cons_append]

/-- A valid member of size `2 · fuel + 1`: `t1` has keys `0, …, fuel` (a right spine), `t2` has
keys `fuel, …, 2 · fuel - 1` (a left spine). The key `fuel` is in both. -/
def bsWitness : Input := ⟨rspine 0 (fuel + 1), lspine fuel fuel⟩

/-- **Bug soundness without the fuel hypothesis is REFUTED**: on `bsWitness` the fuel runs out
exactly when the buggy union reaches the duplicated key `fuel` of `t1`. It drops that node, and
what it keeps is `rspine 0 fuel ++ lspine fuel fuel` in order: a BST with all the bindings of
the two trees (equal values at `fuel`). So P holds on a member. -/
theorem bug_soundness_refuted_without_fuel :
    Valid bsWitness ∧ member bsWitness = true ∧ P bsWitness := by
  have h1 : isBST bsWitness.t1 = true := isBST_rspine 0 (fuel + 1)
  have h2 : isBST bsWitness.t2 = true := isBST_lspine fuel fuel
  have hF : 0 < fuel := by decide
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · cases hm : member bsWitness
    · have hsep := separated_of_not_member hm fuel
        (mem_keys_spine (toList_rspine 0 (fuel + 1)) (by omega)) fuel
        (mem_keys_spine (toList_lspine fuel fuel) (by omega))
      exact absurd hsep (Nat.lt_irrefl _)
    · rfl
  · have hu : toList (Sb_union_6.union bsWitness.t1 bsWitness.t2) = rangeBindings 0 (fuel + fuel) := by
      rw [Sb_union_eq]
      show toList (Sb_union_6.union_ (rspine 0 (fuel + 1)) (lspine fuel fuel) fuel) = _
      rw [Sb_union_spines, toList_spineUnion, ← rangeBindings_append 0 fuel fuel, Nat.zero_add]
    rw [P_iff_PU]
    apply PU_of_sem h1 h2
    · rw [isBST_iff_sorted_toList, hu]; exact sorted_rangeBindings _ _
    · intro k
      show L_find k _ = (L_find k (toList (rspine 0 (fuel + 1)))).or
        (L_find k (toList (lspine fuel fuel)))
      rw [hu, toList_rspine, toList_lspine, L_find_rangeBindings, L_find_rangeBindings,
        L_find_rangeBindings]
      repeat' split
      all_goals first | rfl | omega

/-- The correct union of `rspine s d` and a single key above it, at fuel `d`: the fuel runs out
at the bottom of the spine and the single key is dropped. -/
theorem Sf_union_rspine_single (s d K : Nat) (hK : s + d ≤ K) :
    Sf.union_ (rspine s d) (T E K 0 E) d = rspine s d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    have hb : Sf.below s (T E K 0 E) = E := below_eq_E_of_forall_lt (by simp [keys]; omega)
    have ha : Sf.above s (T E K 0 E) = T E K 0 E :=
      above_eq_self_of_forall_lt (by simp [keys]; omega)
    show T (Sf.union_ E (Sf.below s (T E K 0 E)) d) s 0
      (Sf.union_ (rspine (s + 1) d) (Sf.above s (T E K 0 E)) d) = _
    rw [hb, ha, ih (s + 1) (by omega)]
    cases d <;> rfl

/-- A valid member of size `fuel + 1`: `t1` is the root `fuel` with left child the right spine
`0, …, fuel - 2`; `t2` is the single key `fuel - 1`. -/
def fcWitness : Input := ⟨T (rspine 0 (fuel - 1)) fuel 0 E, T E (fuel - 1) 0 E⟩

/-- **Fix correctness without the fuel hypothesis is REFUTED**: on `fcWitness` the correct
union follows `t2`'s key down the spine of `t1`, runs out of fuel at the bottom and drops it, so
UnionPost fails at the key `fuel - 1`. -/
theorem fix_correctness_refuted_without_fuel :
    Valid fcWitness ∧ member fcWitness = true ∧ ¬ Pf fcWitness := by
  have hl := isBST_rspine 0 (fuel - 1)
  have hlk : ∀ x ∈ keys (rspine 0 (fuel - 1)), x < fuel := fun x hx => by
    obtain ⟨w, hw⟩ := (mem_keys_iff_exists_mem_toList x _).mp hx
    rw [toList_rspine] at hw
    have := (mem_rangeBindings.mp hw).2.2; omega
  have h1 : isBST fcWitness.t1 = true :=
    (isBST_T_iff _ _ _ _).mpr ⟨hl, rfl, hlk, by simp [keys]⟩
  have h2 : isBST fcWitness.t2 = true := rfl
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · cases hm : member fcWitness
    · have := separated_of_not_member hm fuel (mem_keys_T.mpr (Or.inl rfl)) (fuel - 1)
        (mem_keys_T.mpr (Or.inl rfl))
      omega
    · rfl
  · -- The correct union is `T (rspine 0 (fuel - 1)) fuel 0 E`: the key `fuel - 1` is lost.
    have hu : Sf.union fcWitness.t1 fcWitness.t2 = fcWitness.t1 := by
      show Sf.union_ (T (rspine 0 (fuel - 1)) fuel 0 E) (T E (fuel - 1) 0 E) ((fuel - 1) + 1) = _
      have hb : Sf.below fuel (T E (fuel - 1) 0 E) = T E (fuel - 1) 0 E := by
        simp only [Sf.below, show ¬ fuel ≤ fuel - 1 from by decide, ite_false]
      have ha : Sf.above fuel (T E (fuel - 1) 0 E) = E := by
        simp only [Sf.above, show fuel - 1 ≤ fuel from by decide, ite_true]
      rw [Sf.union_succ_T_T, hb, ha,
        Sf_union_rspine_single 0 (fuel - 1) (fuel - 1) (by omega)]
      rfl
    have hk1 : Sf.find (fuel - 1) fcWitness.t1 = none :=
      Sf.find_eq_none_of_not_mem_keys (fun h => by
        rcases mem_keys_T.mp h with h | h | h
        · exact absurd h (by decide)
        · obtain ⟨w, hw⟩ := (mem_keys_iff_exists_mem_toList _ _).mp h
          rw [toList_rspine] at hw
          have := (mem_rangeBindings.mp hw).2.2; omega
        · exact mem_keys_E _ h)
    have hk2 : Sf.find (fuel - 1) fcWitness.t2 = some 0 := by
      simp only [fcWitness, Sf.find, Nat.lt_irrefl, ite_false]
    intro hPf
    apply hPf.2.1 (fuel - 1)
    simp only [SpecSf.prop_UnionPost, implies, h1, ite_true, hu, hk1, hk2, eqb]
    decide

end BST.Claims.union_6
