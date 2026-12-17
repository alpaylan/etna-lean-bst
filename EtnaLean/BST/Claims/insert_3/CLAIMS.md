# BST/insert_3 claims
b: the key k being inserted is already in the tree t, bound to a value different from v (some node of t has key k and value ≠ v; `boundToOther k v t`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BST.Claims.insert_3.bug_soundness` | via `prop_InsertPost_self_fails`: on b, InsertPost on Sb is `some false` at k2 = k. `find_eq_some_of_boundToOther` (uses isBST) turns the all-nodes search into `find k t = some w`, w ≠ v; `find_Sb_insert_self` gives `find k (Sb.insert k v t) = (find k t).or (some v)` = `some w` |
| FC | PROVED | `BST.Claims.insert_3.fix_correctness` | from the library's `SpecSf.prop_InsertPost_valid` / `prop_InsertModel_valid` (holds on every valid input, not just b) |
| FS | PROVED | `BST.Claims.insert_3.fix_soundness` | `Sb_insert_eq_Sf_insert`: off b, every node with key k already holds v, so Sb and Sf return the same tree; Valid is not used |
| FS quantified (if FS is refuted) | n/a | n/a | FS is proved as stated (Sb x = Sf x off b), so no projection, refinement or footprint is needed |

axioms:
```
'BST.Claims.insert_3.bug_soundness' depends on axioms: [propext, Quot.sound]
'BST.Claims.insert_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.Claims.insert_3.fix_soundness' depends on axioms: [propext, Quot.sound]
```

what was hard: little. The one step that needs the invariant is the bridge in bug soundness: `boundToOther` searches every node, while `find` descends. On a BST, a node with key k in the left (right) subtree forces k < k' (k' < k), so the descent reaches it (`mem_keys_of_boundToOther` + `isBST_T_iff`). `Sb_insert_3.find` and `Sf.find` are separate constants with the same code; `Sb_find_eq_Sf_find` identifies them so that the library's `Sf` lemmas apply. Fix soundness needs no invariant because b is checked at every node, including the one the descent stops at.
