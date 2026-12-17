# BST/insert_1 claims
b: the tree contains at least one key different from the inserted key k (`(keys t).any (· ≠ k)`).
Mechanism: on a non-empty tree, `Sb_insert_1.insert` returns the singleton `T E k v E` and drops the whole input tree.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BST.Claims.insert_1.bug_soundness` | Take a key k2 ≠ k of t. In a BST, `find k2 t = some w` (`Sf.find_isSome_iff_mem_keys`), but `find k2 (T E k v E) = none`, so InsertPost at k2 is `some false` (`sb_prop_InsertPost_fails`). The mutant's `find` equals `Sf.find` (`sb_find_eq`). |
| FC | PROVED | `BST.Claims.insert_1.fix_correctness` | From `SpecSf.prop_InsertPost_valid` and `prop_InsertModel_valid`. It holds on every valid input, so b is not used. |
| FS | PROVED | `BST.Claims.insert_1.fix_soundness` | ¬b on a BST means t = E or t = T E k v' E (`eq_E_or_single_of_keys_eq`). On both, Sb and Sf return `T E k v E`. `Valid` is needed: on the non-BST `T (T E 0 1 E) 0 2 E` with k = 0, b is false but Sb ≠ Sf (checked by `decide`, not kept as a theorem since non-BSTs are outside the claim). |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `BST.Claims.insert_1.fix_changes_output` (extra) | Also proved: `Valid x → member x = true → Sb x ≠ Sf x`. With FS, this makes r = ¬b an exact footprint, so ¬r = b exactly and the fix changes nothing outside b. |

axioms:
```
'BST.Claims.insert_1.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.insert_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.insert_1.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.insert_1.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: very little, as OUTCOME.md predicted. The one subtlety is that FS needs `Valid`: the Rocq guide's FS does not assume validity, but its predicate is different. This b only constrains which keys occur, so without the BST invariant a tree can repeat k in a child. Otherwise the proof needed two bridging lemmas: the mutant's `find` is `Sf.find` (both namespaces have their own copy), and the mutant's `insert` is the constant singleton.
