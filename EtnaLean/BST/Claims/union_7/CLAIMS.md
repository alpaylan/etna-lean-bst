# BST/union_7 claims
b: both trees are non-empty, their root keys differ, and the two root keys do not separate the trees. Let `s` be the tree with the smaller root `ks` and `b` the one with the larger root `kb`. Then `b`'s left subtree has a key `≤ ks`, or `s`'s right subtree has a key `≥ kb` (`rootsCross`, tried in both orders).

S = `union x.t1 x.t2` (= `union_ t1 t2 fuel`, `fuel = 100000`). The mutant does not split either tree at the other's root. With roots `k < k'` it returns `T l k v (T (union_ r l' f) k' v' r')`. With `k > k'` it swaps the arguments, which spends one unit of fuel.

| claim | status | theorem | note |
|---|---|---|---|
| BS | RESTRICTED (`Sf.size x.t1 + Sf.size x.t2 < fuel`); REFUTED without it | `BST.Claims.union_7.bug_sound`; without the bound: `bug_sound_refuted_without_fuel_bound` | The roots cross, so the crossing key `j` lands on the wrong side of a root. A key `≤ ks` from `lb` ends up right of `ks`, or a key `≥ kb` from `rs` ends up left of `kb`. Then `UnionValid` fails (`isBST_Sb_union_eq_false_of_member`). The swap case takes one more step (`Sb_union_succ_gt`). The key survives the inner `union_ rs lb f` by `mem_keys_Sb_union_of_lt`: fuel above `size a + size b` keeps every key. The swap does not shrink the trees, but the `<` step after it drops both roots, so the total size is enough. **Without the bound:** a valid member input of total size 200002. `t1 = T (T E 0 0 E) 1 0 r` and `t2 = T l' 100001 0 E`, where `r` is a left spine of keys `2..100000` and `l'` is the same spine on top of `T E 0 0 E`. The inner call descends the common spine and reaches `(E, T E 0 0 E)` with fuel 0, which drops the crossing key `0`. `0` is also in `t1`, so the buggy output is a BST with the right bindings, and P holds. This is proved over a symbolic spine length (`Sb_union_leftSpine`, `P_of_find_eq`), not with `decide`. |
| FC | RESTRICTED (`Sf.size x.t1 < fuel`); REFUTED without it | `BST.Claims.union_7.fix_correct`; without the bound: `fix_correct_refuted_without_fuel_bound` | Follows from the library's `SpecSf.prop_Union{Valid,Post,Model}_valid` (`Pf_of_valid`). `member` is not used. **Without the bound:** `t1` = a left spine of keys `0..100000` (size 100001) and `t2 = T E 0 0 E`, a member input (`0 < 100000` and `t1`'s left subtree holds `0`). `Sf.union_` carries `t2` down the spine and reaches key `0` at depth 100000 with no fuel left (`zero_not_mem_keys_Sf_union_leftSpine`). So `UnionPost` fails at key `0`. |
| FS | REFUTED | `BST.Claims.union_7.fix_sound_refuted` | The smallest witness (total size 2; with size ≤ 1 both codes return the non-empty tree) is `t1 = T E 1 0 E`, `t2 = T E 0 0 E`. It is valid and has `member = false`, since roots that cross need a third key. Sb swaps and returns `T E 0 0 (T E 1 0 E)`. Sf returns `T (T E 0 0 E) 1 0 E`. Checked by `decide`, at fuel 100000. |
| FS quantified (exact footprint) | PROVED (`Sf.size x.t1 + Sf.size x.t2 < fuel`) | `Sb_union_eq_Sf_union_iff_agree`, `footprint_sound`, `footprint_exact`, `agree_eq_false_of_member`, `incompleteness_witness`, `collateral_witness`, `P_iff_Pf_of_toList_eq` | Footprint r = `agree` (the Rocq guide's `Agree`). Descend through equal roots. At the first differing roots, the left root must be the smaller one, its right subtree must be empty, and every key of the right tree must be above it. On valid inputs, `Sb x = Sf x ↔ agree`. **b ⊆ ¬r** (`agree_eq_false_of_member`): on b the buggy output is not a BST and the correct one is. **¬r ⊄ b.** The rest, ¬r ∖ b, splits into two non-empty parts. (1) **B ∖ b, predicate incompleteness** (`incompleteness_witness`, smallest, total size 4): `t1 = T (T E 1 0 E) 2 0 E`, `t2 = T E 0 0 (T E 1 1 E)`. The roots separate, so b is false. After the swap the inner call meets key 1 at equal roots and keeps t2's value, so `UnionPost` fails at key 1. This is OUTCOME's gap kind 2; kinds 1 and 3 are also in B ∖ b. (2) **F ∖ B, true collateral** (`collateral_witness`): the FS witness. The outputs differ, but Sb's output already satisfies P. The difference is only the tree's shape. Factoring lemma `P_iff_Pf_of_toList_eq`: when both outputs are BSTs, P reads the output only through `toList`. So on F ∖ B the fix changes shape, not bindings. No projection α works on all of ¬b. If P factored through α and α(Sb) = α(Sf) held on ¬b, P would hold on B ∖ b, and it does not. |

b is not vacuous: the `example` in the "b is not vacuous" section of `Claims.lean` proves `Valid ∧ member` by `decide` for `⟨T E 0 0 (T E 2 0 E), T E 1 0 E⟩`.

axioms:
```
'BST.Claims.union_7.bug_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.bug_sound_refuted_without_fuel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.fix_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.fix_correct_refuted_without_fuel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.fix_sound_refuted' depends on axioms: [propext]
'BST.Claims.union_7.Sb_union_eq_Sf_union_iff_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.footprint_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.footprint_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.agree_eq_false_of_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.incompleteness_witness' depends on axioms: [propext]
'BST.Claims.union_7.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_7.P_iff_Pf_of_toList_eq' depends on axioms: [propext, Quot.sound]
```

what was hard:
- **The fuel bound for key preservation.** OUTCOME.md and the Rocq guide both flag it. The swap arm spends fuel without shrinking the trees, so plain induction on `f` does not go through. The Rocq guide assumes `2·(size t1 + size t2) < fuel`. Here `size t1 + size t2 < fuel` is enough, because every swap is followed by a `<` step that drops both roots. In Lean this needed well-founded recursion on `f`, with the `<` step factored out (`mem_keys_Sb_union_succ_lt`) so that the recursive calls are visible to the termination checker.
- **The footprint's `<` direction.** From `Sb = Sf`, the correct output is a BST, so the buggy one is too, and every key of `l2` is above `k1`. Comparing roots of the right subtrees then forces `r1 = E`.
- **The witnesses without a fuel bound.** These had to be about 10^5 nodes. Each one is a symbolic left spine (`leftSpine`), with lemmas over its length: keys, BST, size, `union_` through a common spine. P is then established from lookups alone (`P_of_find_eq`, `find_of_allZero`), so nothing of size 10^5 is ever evaluated.
- The small witnesses (`decide` at fuel 100000) checked quickly.
- b only looks at the roots, so FS is false for two independent reasons: predicate incompleteness (B ∖ b) and fix collateral (F ∖ B). The footprint, not a projection, is the quantification that fits.
