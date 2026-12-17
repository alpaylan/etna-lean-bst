# BST/insert_2 claims
b: take the left spine of t (the root, its left child, that child's left child, ...). b holds when
some spine key is ≤ k, the greatest such key m is strictly less than k, and the bug is not masked.
It is masked when m's value w is already v and t already binds k to v
(`L_find k (toList t) = some v`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BST.Claims.insert_2.bug_soundness` | `Valid x → member x = true → ¬ P x`. `find_sb_insert_of_spineFloor_lt`: when the floor m < k, the buggy output's lookups are t's, except that m maps to v (no invariant needed). If w ≠ v, InsertPost fails at k2 = m (`some v ≠ some w`). Otherwise InsertPost fails at k2 = k: the output finds `find k t = L_find k (toList t) ≠ some v` (`Sf.find_eq_L_find` on the BST). InsertModel is never needed. |
| FC | PROVED | `BST.Claims.insert_2.fix_correctness` | `Valid x → member x = true → Pf x`, from `SpecSf.prop_InsertPost_valid` and `prop_InsertModel_valid`. |
| FS | PROVED | `BST.Claims.insert_2.fix_soundness` | `Valid x → member x = false → Sb.insert x.k x.v x.t = Sf.insert x.k x.v x.t`. `sb_insert_eq_sf_insert` (no invariant) works by induction along the left descent. There are three cases. Going left (k < k') uses the IH. At the root with k' = k, both sides are `T l k v r`. At the root with k' < k, masking gives v' = v and `find k r = some v`, so `Sf.insert k v r = r` (`sf_insert_of_find`). Validity is used only to turn b's `L_find k (toList t)` into `find k t`. |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `BST.Claims.insert_2.footprint_exact` | Extra result: `Valid x → member x = true → Sb ≠ Sf`. If the outputs were equal, then P = Pf (`P_of_Pf_of_insert_eq`, since `Sb.find = Sf.find` by `sb_find_eq_sf_find`), which contradicts BS together with FC. So on valid inputs the exact footprint of the fix is r = ¬b: ¬r = b, there is no change outside b, and b misses nothing in the footprint. |

axioms:
```
'BST.Claims.insert_2.bug_soundness' depends on axioms: [propext, Quot.sound]
'BST.Claims.insert_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.insert_2.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.insert_2.footprint_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: not much. The key step was to state the buggy output's lookups relative to
`spineFloor` (`find_sb_insert_of_spineFloor_lt`) rather than through `toList`. With that, BS needs
only InsertPost at two keys, and the lemmas about the left descent need no BST invariant. The BST
invariant enters only where b speaks about `L_find … (toList t)` (via `Sf.find_eq_L_find`). The
rest was Lean bookkeeping: `obtain ⟨rfl, rfl⟩` substitutes the bound names, and `simp`'s normal
forms for `¬(a ∧ b)` (Prop) and `!(a && b)` (Bool) differ, so `member_eq_true_iff` splits cases
explicitly.
