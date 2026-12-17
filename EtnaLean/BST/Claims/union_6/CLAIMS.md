# BST/union_6 claims
b: some key of t1 is ≥ some key of t2, i.e. it is not the case that every key of t1 is strictly below every key of t2. Inputs where either tree is empty are never members.

S = `union x.t1 x.t2` = `union_ x.t1 x.t2 fuel` (`fuel = 100000`). The buggy union of two non-empty trees is
`T l1 k1 v1 (T (union_ r1 l2 f) k2 v2 r2)`. While the fuel lasts it concatenates the in-order bindings
(`toList_Sb_union_`: `toList (union_ a b f) = toList a ++ toList b` when `size a < f`). So its output is a BST
exactly when every key of t1 is below every key of t2, which is `¬ member`.

Fuel hypothesis for the RESTRICTED rows: `Sf.size x.t1 < fuel`. Both unions spend one unit of fuel per level and
recurse on a strict subtree of t1 at each level (Sb on `r1`, Sf on `l1`/`r1`), so this hypothesis means no node is
ever dropped. It is the same hypothesis as `Lib/Sf.lean` (`isBST_union`, `toList_union`, ...), and it is weaker
than `size t1 + size t2 < fuel`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | RESTRICTED (`Sf.size x.t1 < fuel`); REFUTED without it | `bug_soundness`; `bug_soundness_refuted_without_fuel` | With enough fuel, a member's buggy output is not a BST, so UnionValid is `some false` (`keys_lt_of_isBST_Sb_union_`: a BST output gives `sorted (toList t1 ++ toList t2)`). Without the hypothesis: `bsWitness` = (`rspine 0 (fuel+1)`, keys 0..fuel as a right spine; `lspine fuel fuel`, keys fuel..2·fuel−1 as a left spine), 2·fuel+1 nodes. This is the minimum size at which the buggy union can drop a node. The fuel runs out exactly at t1's last node `fuel`, which is the key it shares with t2 (same value 0). What remains is a BST holding every binding, so P holds on a member. The proof is by induction on the spine length (`Sb_union_spines`), not `decide`. |
| FC | RESTRICTED (`Sf.size x.t1 < fuel`); REFUTED without it | `fix_correctness`; `fix_correctness_refuted_without_fuel` | From `BST.SpecSf.prop_Union{Valid,Post,Model}_valid`. It holds on every valid input, members or not. Without the hypothesis: `fcWitness` = (`T (rspine 0 (fuel−1)) fuel 0 E`, `T E (fuel−1) 0 E`), fuel+1 nodes. This is the minimum, since Sf needs a t1 path of `fuel` nodes and a non-empty t2. The member holds because `fuel ≥ fuel−1`. The correct union carries t2's key down the spine and loses it when the fuel runs out (`Sf_union_rspine_single`), so the output is t1 and UnionPost fails at key `fuel−1`. |
| FS | REFUTED | `fix_soundness_refuted` | `fsWitness` = (`T E 0 0 (T E 1 0 E)`, `T E 2 0 E`), checked by `decide` (at the real fuel). It is valid, and it is not a member because the keys are separated. Sb = `T E 0 0 (T (T E 1 0 E) 2 0 E)` and Sf = `T E 0 0 (T E 1 0 (T E 2 0 E))`: same bindings, different shape. No smaller witness exists: on a non-member with both trees non-empty, the trees differ only if t1's root has a right child (`Agree`), so the witness needs at least 2 + 1 nodes. |
| FS quantified: projection α = `toList` | RESTRICTED (`Sf.size x.t1 < fuel`) | `fix_soundness_toList`, factoring lemma `PU_congr_toList` (with `P_iff_PU`, `Pf_iff_PU`, `isBST_iff_sorted_toList`), corollary `fix_soundness_P` | `Valid x → member x = false → toList (Sb x) = toList (Sf x)`. Factoring: `P x ↔ PU t1 t2 (Sb x)` and `Pf x ↔ PU t1 t2 (Sf x)` for one predicate `PU` (UnionValid ∧ UnionPost ∀k ∧ UnionModel of an output u). On valid inputs, PU reads u only through `toList u`: `isBST u = sorted (toList u)`, and on a BST `find = L_find ∘ toList`. Corollary: on valid non-members, `P x ↔ Pf x`. |
| FS quantified: exact footprint r = `Agree` | RESTRICTED (`Sf.size x.t1 < fuel`) | `footprint_sound`, `footprint_exact` (from `Sb_union_eq_Sf_union_iff`); `not_agree_of_member`, `not_agree_not_member` | `Agree t1 t2` holds when t1 = E, or t2 = E, or t1's root has no right subtree and every key of t2 is above that root. Valid inputs satisfy `Agree → Sb = Sf` and `¬Agree → Sb ≠ Sf`. Footprint vs b: b ⊆ ¬Agree (`not_agree_of_member`: every member changes). ¬Agree ⊄ b (`not_agree_not_member`: `fsWitness`). ¬Agree ∖ b is the set of valid non-members with both trees non-empty and t1's root's right subtree non-empty. There, Sb hangs t2 at the root's right child, while Sf places t2 at the bottom of t1's right spine. The shapes differ, but by α the bindings are the same, so P cannot see these changes. They are changes of the fix outside the bug, not predicate incompleteness. |

axioms:
```
'BST.Claims.union_6.bug_soundness' depends on axioms: [propext, Quot.sound]
'BST.Claims.union_6.bug_soundness_refuted_without_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_6.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_6.fix_correctness_refuted_without_fuel' depends on axioms: [propext, Quot.sound]
'BST.Claims.union_6.fix_soundness_refuted' depends on axioms: [propext]
'BST.Claims.union_6.fix_soundness_toList' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_6.PU_congr_toList' depends on axioms: [propext, Quot.sound]
'BST.Claims.union_6.P_iff_PU' depends on axioms: [propext, Quot.sound]
'BST.Claims.union_6.Pf_iff_PU' depends on axioms: [propext]
'BST.Claims.union_6.fix_soundness_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_6.footprint_sound' depends on axioms: [propext, Quot.sound]
'BST.Claims.union_6.footprint_exact' depends on axioms: [propext, Quot.sound]
'BST.Claims.union_6.not_agree_of_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.union_6.not_agree_not_member' depends on axioms: [propext]
```

what was hard:
- **The fuel.** All three claims hold only while the fuel lasts. The two refutations without the hypothesis need witnesses with more than 10^5 nodes, so `decide` cannot check them. They are stated over the real `fuel` and proved by induction on generic spines (`rspine`, `lspine`, `spineUnion`; `toList` is `rangeBindings`). The BS witness answers the open question in OUTCOME.md ("could the lost nodes be exactly the duplicated ones while the rest stays a BST?"): yes. When the buggy union runs out of fuel at a key that t1 and t2 share with equal values, it loses nothing that P can see.
- **P on the buggy code** uses `Sb_union_6.find`, a separate constant with the same text as `Sf.find`. It is moved to `Sf.find` (`Sb_find_eq_Sf_find`), and the `match` in UnionPost then compiles to a different matcher, so `P_iff_PU` closes with `Iff.rfl` after `simp only`. With this, P and Pf are one predicate `PU` of the output, and the projection's factoring lemma is stated once.
- `isBST ⇔ sorted ∘ toList` (`isBST_iff_sorted_toList`) is not in Lib, which has only the forward direction. The factoring lemma and the spine witnesses need the converse.
- Building `Claims.lean` takes about 15 s.
