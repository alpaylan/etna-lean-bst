# BST/union_8 claims

b: some key k is in both trees with different values, and the search paths to k in t1 (pa) and
in t2 (pb), once their common prefix is removed, have one of two shapes: (R) pb turns only right
(every key < k), and either pa turns left somewhere (has a key > k) or the largest key on only
one of the two paths is on pb; (L) pb is a single key b > k, pa turns only left (every key > k),
and pa starts above b.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` | `Valid x → member x = true → ¬ P x`, any fuel. UnionPost fails at the key that `member` names: Sb's union returns t2's value there, or nothing if the fuel runs out (`exists_wrong_key_of_member`). |
| FC | RESTRICTED | `fix_correctness` | Extra hypothesis `Sf.size x.t1 < fuel`, the library's bound for Sf's union: Sf recurses on t1's subtrees and uses one fuel unit per level. **REFUTED without it**: `fix_correctness_refuted_without_fuel`. The witness `fcWitness` has t1 = a left spine with keys 1..fuel+1 (height fuel+1) and t2 = `T E 0 0 (T E (fuel+1) 1 E)`. It is valid and a member (root key shared with a different value, shape R), and Sf's union loses key 1, so UnionPost fails at 1. The proof is by general lemmas, not `decide`. |
| FS | REFUTED | `fix_soundness_refuted` | `fsWitness` = (t1 = `T E 1 0 E`, t2 = `T E 0 0 E`), by `decide`. There is no shared key, so it is not a member, but the root 1 > 0 takes the swap arm. Sb gives `T E 0 0 (T E 1 0 E)` and Sf gives `T (T E 0 0 E) 1 0 E`. |
| FS quantified | exact footprint, RESTRICTED to `Sf.size x.t1 < fuel` | `footprint_sound`, `footprint_exact` (both from `union_eq_iff_noSwap`) | r = `noSwap t1 t2`: the buggy recursion never reaches its swap arm `k > k'`, i.e. at every node it visits, t1's root ≤ the restricted t2's root. With Sf's fuel bound and `Valid x`: `noSwap → Sb x = Sf x`, and `¬noSwap → Sb x ≠ Sf x`. **b ⊆ ¬r**: `noSwap_false_of_member`. **¬r ⊄ b**, so the answer to "is ¬r ⊆ b?" is no. `¬r ∖ b` contains (1) pure shape changes such as `fsWitness`: `fsWitness_shape_only` shows the same in-order bindings (`toList`) on both codes, i.e. changes the fix makes outside the bug; and (2) misses of b such as `missWitness` = (`T E 1 0 (T (T E 2 0 E) 4 0 E)`, `T (T E 2 1 E) 3 0 E`): `missWitness_fails_P` shows it is valid, not a member, and has ¬P (UnionPost at key 2), i.e. predicate incompleteness. A projection α with a factoring lemma is not possible for this b: on `missWitness` P fails on Sb and holds on Sf, so any α that P reads the output through must separate the two outputs on a non-member. |

axioms:
```
'BST.Claims.union_8.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_8.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_8.fix_soundness_refuted' depends on axioms: [propext]
'BST.Claims.union_8.footprint_sound' depends on axioms: [propext, Quot.sound]
'BST.Claims.union_8.footprint_exact' depends on axioms: [propext, Quot.sound]
'BST.Claims.union_8.noSwap_false_of_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_8.fsWitness_shape_only' depends on axioms: [propext]
'BST.Claims.union_8.missWitness_fails_P' depends on axioms: [propext]
'BST.Claims.union_8.fix_correctness_refuted_without_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- **Turning b's path shapes into the tree recursion.** b is stated over search paths in the
  original trees, but `union_` recurses on restrictions (`below`/`above`) and swaps its
  arguments. The proof splits in two. `Win.lean` defines `win k A B`, a merge that replays
  `union_` on the two search paths alone: equal heads drop, the smaller head is emitted and the
  other path is filtered to k's side of it, and the swap negates the result. `find_union_eq_win`
  (Claims.lean) shows that for a key k in both BSTs, Sb's union at k is none (fuel exhausted) or
  the value of the tree `win` picks. Its key fact is that restricting a BST filters k's search
  path (`pathTo_below`, `pathTo_above`). The strong induction on the fuel handles the swap arm,
  which spends a fuel unit without shrinking the trees, and it never needs a fuel bound.
- **The shapes on lists.** Shape (R) with a left turn in pa (`win_of_above_of_below`) needs a
  joint induction: while pb stays below k, every key of pa above k survives every filter, and
  this holds whichever tree is currently first. Shape (R) with both paths below k
  (`win_eq_topOfDifferenceIn`) is the merge argument: `win` equals `topOfDifferenceIn`. The swap
  step (`topOfDifferenceIn_cons_right`) needs the largest element of the symmetric difference
  to exist (`exists_max_of_exists`, `topOfDifferenceIn_total`). Shape (L) is one swap step,
  after which the first tree's root is k and every key left on the other path is above k.
- **Fuel.** BS needs no fuel bound: when the fuel runs out, k is lost, and UnionPost still
  fails at k. FC and the footprint need Sf's bound. The FC refutation without the bound needs a
  tree of height fuel + 1, too large for `decide`, so it goes through lemmas on a symbolic left
  spine. The member check rewrites `L_find ∘ toList` to `find` so that the 10^5-element list is
  never built.
