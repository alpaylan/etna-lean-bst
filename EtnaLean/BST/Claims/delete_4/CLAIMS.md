# BST/delete_4 claims
b: the tree is non-empty and the key to delete is not the key at its root (`t = T l k' v' r` with
`k ≠ k'`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BST.Claims.delete_4.bug_soundness` | `DeletePost` fails at `k2 = k'` (root key): the buggy `delete` recurses into one subtree without rebuilding the node, so its keys all lie strictly on one side of `k'` (`mem_keys_Sb_delete`, `find_root_Sb_delete`), while `find k' t = some v'`. |
| FC | PROVED | `BST.Claims.delete_4.fix_correctness` | from `SpecSf.prop_DeletePost_valid` / `prop_DeleteModel_valid`; `member` is unused (Pf holds on every valid input). |
| FS | PROVED | `BST.Claims.delete_4.fix_soundness` | off b the tree is `E` (both return `E`) or its root key is `k` (both return `join l r`; `Sb_join_eq_Sf_join`). Validity is not used. |
| FS quantified (if FS is refuted) | not applicable | — | FS holds as stated. |

axioms:
```
'BST.Claims.delete_4.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.delete_4.fix_correctness' depends on axioms: [propext, Quot.sound]
'BST.Claims.delete_4.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The mutant's `join` and `find` are separate definitions from `Sf`'s, so
two equality lemmas (`Sb_join_eq_Sf_join`, `Sb_find_eq_Sf_find`, by induction) let the proofs
reuse the `Sf` library (`mem_keys_join`, `find_eq_none_of_not_mem_keys`). The only new induction
is "keys of the buggy `delete k s` ⊆ keys of `s`".
