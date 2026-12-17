# BST/delete_5 claims
b: the key k to delete is present in t but is not t's root key, so it lies strictly inside the left or right subtree (`t = T l k' v r`, `k ≠ k'`, `k ∈ keys l ++ keys r`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BST.Claims.delete_5.bug_sound` | On a BST whose root key is not k, the swapped comparisons send the descent into the subtree that cannot hold k, so `Sb.delete k t = t` (`Sb_delete_eq_self_of_ne_root`). k is a key of t, so `(k, v) ∈ toList t` but not in `deleteKey k (toList t)`, so `DeleteModel` fails. |
| FC | PROVED | `BST.Claims.delete_5.fix_correct` | Directly from the library's `SpecSf.prop_DeletePost_valid` and `prop_DeleteModel_valid` (the hypothesis `member x = true` is unused). |
| FS | PROVED | `BST.Claims.delete_5.fix_sound` | `member x = false` leaves three cases: `t = E` (both `E`), k is the root key (both run `join l r`, and `join_eq_Sf_join` shows the two joins agree), k is not a key of t (both deletes return t: `Sb_delete_eq_self_of_not_mem_keys`, `Sf_delete_eq_self_of_not_mem_keys`). The output trees are equal, not just their bindings. Validity is not used. |
| FS quantified (if FS is refuted) | n/a (FS PROVED) | `BST.Claims.delete_5.fix_changes_on_member` | FS holds as stated, so no projection, refinement or footprint is needed. Extra: on valid inputs in b, `Sb x ≠ Sf x` (Sb returns t, Sf drops k from `toList`). With `fix_sound`, the exact footprint of the fix on valid inputs is b, so no fix change falls outside b. |

b is not vacuous: the example at the end of `Claims.lean` proves `Valid ∧ member` with `decide` for `⟨T (T E 0 0 E) 1 0 E, 0⟩`.

axioms:
```
'BST.Claims.delete_5.bug_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.delete_5.fix_correct' depends on axioms: [propext, Quot.sound]
'BST.Claims.delete_5.fix_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.delete_5.fix_changes_on_member' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: very little. The key step is the one OUTCOME.md predicted: a BST's invariant keeps k out of the subtree the buggy descent enters. In fact it only needs to hold one level down. If `k' < k`, then k is not in l (all of l's keys are below k'), and the buggy delete of an absent key is the identity, which needs no invariant. So the "all keys < k" lemma reduces to the invariant-free `delete_eq_self_of_not_mem_keys`. Refuting `DeleteModel` through `toList`/`deleteKey` avoided relating `Sb.find` to `Sf.find`. The only Lean friction was that `Sb_delete_5.join` and `Sf.join` are distinct constants, so they need a structural-recursion equality lemma.
