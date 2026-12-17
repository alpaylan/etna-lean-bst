# bst-lean — Injected Bugs

Binary Search Tree property-based testing workload (Lean 4).

Total mutations: 8

## Bug Index

| # | Variant | Name | Location | Injection | Fix Commit |
|---|---------|------|----------|-----------|------------|
| 1 | `delete_4` | `delete_4` | `EtnaLean/BST/Impl.lean:58` | `marauders` | — |
| 2 | `delete_5` | `delete_5` | `EtnaLean/BST/Impl.lean:64` | `marauders` | — |
| 3 | `insert_1` | `insert_1` | `EtnaLean/BST/Impl.lean:29` | `marauders` | — |
| 4 | `insert_2` | `insert_2` | `EtnaLean/BST/Impl.lean:33` | `marauders` | — |
| 5 | `insert_3` | `insert_3` | `EtnaLean/BST/Impl.lean:38` | `marauders` | — |
| 6 | `union_6` | `union_6` | `EtnaLean/BST/Impl.lean:89` | `marauders` | — |
| 7 | `union_7` | `union_7` | `EtnaLean/BST/Impl.lean:94` | `marauders` | — |
| 8 | `union_8` | `union_8` | `EtnaLean/BST/Impl.lean:101` | `marauders` | — |

## Property Mapping

| Variant | Property | Witness(es) |
|---------|----------|-------------|
| `delete_4` | `DeletePost` | `((BST.Tree.T (BST.Tree.E) 9 0 (BST.Tree.E)) 0 9)`, `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)` |
| `delete_4` | `DeleteModel` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1)` |
| `delete_4` | `InsertDelete` | `(BST.Tree.E 0 1 0)` |
| `delete_4` | `DeleteInsert` | `(BST.Tree.E 0 1 0)` |
| `delete_4` | `DeleteDelete` | `((BST.Tree.T (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 8 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) 9 8)` |
| `delete_4` | `DeleteUnion` | `((BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 4)`, `((BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 2)` |
| `delete_4` | `UnionDeleteInsert` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) BST.Tree.E 1 0)` |
| `delete_5` | `DeletePost` | `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 4 0 (BST.Tree.E)) 2 2)` |
| `delete_5` | `DeleteModel` | `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 4 0 (BST.Tree.E)) 2)`, `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E))) 4)` |
| `delete_5` | `DeleteInsert` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 8 8 0)`, `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 0 0 0)` |
| `delete_5` | `DeleteDelete` | `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 6 0 (BST.Tree.E)) 1 6)`, `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 6 0 (BST.Tree.E)) 10 0 (BST.Tree.E)) 6 10)` |
| `delete_5` | `DeleteUnion` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 5 0 (BST.Tree.E)) 5)`, `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 10 0 (BST.Tree.E)) 10)` |
| `delete_5` | `UnionDeleteInsert` | `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) 5 0 (BST.Tree.E)) BST.Tree.E 4 1)`, `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0 (BST.Tree.E)) BST.Tree.E 0 1)` |
| `insert_1` | `InsertPost` | `((BST.Tree.T (BST.Tree.E) 5 0 (BST.Tree.E)) 0 5 0)`, `((BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 0 7 0)` |
| `insert_1` | `InsertModel` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)`, `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 0 0)` |
| `insert_1` | `InsertInsert` | `(BST.Tree.E 0 1 0 0)` |
| `insert_1` | `InsertUnion` | `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)` |
| `insert_1` | `DeleteInsert` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 8 8 0)`, `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 0 0 0)` |
| `insert_1` | `UnionDeleteInsert` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) BST.Tree.E 1 0)` |
| `insert_2` | `InsertPost` | `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 2 1 1)`, `((BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 9 7 1)` |
| `insert_2` | `InsertModel` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)` |
| `insert_2` | `InsertInsert` | `(BST.Tree.E 0 1 0 0)` |
| `insert_2` | `InsertDelete` | `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 2 1 0)`, `((BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 9 7 0)` |
| `insert_2` | `InsertUnion` | `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)` |
| `insert_2` | `DeleteInsert` | `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 1 2 0)`, `((BST.Tree.T (BST.Tree.E) 0 1 (BST.Tree.E)) 0 1 0)` |
| `insert_2` | `UnionDeleteInsert` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) BST.Tree.E 1 0)` |
| `insert_3` | `InsertPost` | `((BST.Tree.T (BST.Tree.E) 8 0 (BST.Tree.E)) 8 8 1)`, `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 0 0 1)` |
| `insert_3` | `InsertModel` | `((BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2 1)`, `((BST.Tree.T (BST.Tree.E) 5 0 (BST.Tree.E)) 5 1)` |
| `insert_3` | `InsertInsert` | `(BST.Tree.E 6 6 1 0)`, `(BST.Tree.E 6 6 0 1)` |
| `insert_3` | `InsertDelete` | `((BST.Tree.T (BST.Tree.E) 8 0 (BST.Tree.E)) 8 8 1)`, `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 0 0 1)` |
| `insert_3` | `InsertUnion` | `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2 1)`, `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 7 1)` |
| `insert_3` | `UnionDeleteInsert` | `((BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) BST.Tree.E 4 1)`, `((BST.Tree.T (BST.Tree.E) 10 0 (BST.Tree.E)) BST.Tree.E 10 1)` |
| `union_6` | `UnionValid` | `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))`, `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))` |
| `union_6` | `UnionPost` | `((BST.Tree.T (BST.Tree.E) 5 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2)`, `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 0)` |
| `union_6` | `UnionModel` | `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))`, `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))` |
| `union_6` | `InsertUnion` | `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 0 0)` |
| `union_6` | `DeleteUnion` | `((BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2)` |
| `union_6` | `UnionDeleteInsert` | `((BST.Tree.T (BST.Tree.E) 13 0 (BST.Tree.E)) BST.Tree.E 0 0)`, `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) BST.Tree.E 0 0)` |
| `union_6` | `UnionUnionIdem` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))` |
| `union_6` | `UnionUnionAssoc` | — |
| `union_7` | `UnionValid` | `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 2 0 (BST.Tree.E)))` |
| `union_7` | `UnionPost` | `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) 21 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 4 1 (BST.Tree.E)) 4)`, `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 2 0 (BST.Tree.E)) 0)` |
| `union_7` | `UnionModel` | `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 2 0 (BST.Tree.E)))` |
| `union_7` | `InsertUnion` | `(BST.Tree.E (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) 0 0)`, `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E))) 1 0)` |
| `union_7` | `DeleteUnion` | `((BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) 5 0 (BST.Tree.E)) 4)` |
| `union_7` | `UnionDeleteInsert` | `((BST.Tree.T (BST.Tree.E) 13 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 18 0 (BST.Tree.E)) 0 0)`, `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 4 0 (BST.Tree.E)) BST.Tree.E 1 0)` |
| `union_7` | `UnionUnionAssoc` | `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 12 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)))` |
| `union_8` | `UnionPost` | `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 7 1 (BST.Tree.E)) 7)`, `((BST.Tree.T (BST.Tree.E) 8 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 8 1 (BST.Tree.E))) 8)` |
| `union_8` | `UnionModel` | `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 14 0 (BST.Tree.E)) 18 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 18 1 (BST.Tree.E))))` |
| `union_8` | `InsertUnion` | `((BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2 1)`, `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E))) 7 1)` |
| `union_8` | `DeleteUnion` | `((BST.Tree.T (BST.Tree.T (BST.Tree.T (BST.Tree.E) 1 1 (BST.Tree.E)) 3 0 (BST.Tree.E)) 4 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) 4)` |
| `union_8` | `UnionDeleteInsert` | `((BST.Tree.T (BST.Tree.T (BST.Tree.T (BST.Tree.E) 8 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) 10 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 8 1 (BST.Tree.E)) 12 0 (BST.Tree.E)) 9 0)` |
| `union_8` | `UnionUnionAssoc` | `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 13 0 (BST.Tree.E)) 14 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 14 1 (BST.Tree.E)))` |

## Framework Coverage

| Property | bespoke | typeBased | basaltDirect | basaltByInsertion |
|----------|--------:|----------:|-------------:|------------------:|
| `InsertValid` | ✓ | ✓ | ✓ | ✓ |
| `DeleteValid` | ✓ | ✓ | ✓ | ✓ |
| `UnionValid` | ✓ | ✓ | ✓ | ✓ |
| `InsertPost` | ✓ | ✓ | ✓ | ✓ |
| `DeletePost` | ✓ | ✓ | ✓ | ✓ |
| `UnionPost` | ✓ | ✓ | ✓ | ✓ |
| `InsertModel` | ✓ | ✓ | ✓ | ✓ |
| `DeleteModel` | ✓ | ✓ | ✓ | ✓ |
| `UnionModel` | ✓ | ✓ | ✓ | ✓ |
| `InsertInsert` | ✓ | ✓ | ✓ | ✓ |
| `InsertDelete` | ✓ | ✓ | ✓ | ✓ |
| `InsertUnion` | ✓ | ✓ | ✓ | ✓ |
| `DeleteInsert` | ✓ | ✓ | ✓ | ✓ |
| `DeleteDelete` | ✓ | ✓ | ✓ | ✓ |
| `DeleteUnion` | ✓ | ✓ | ✓ | ✓ |
| `UnionDeleteInsert` | ✓ | ✓ | ✓ | ✓ |
| `UnionUnionIdem` | ✓ | ✓ | ✓ | ✓ |
| `UnionUnionAssoc` | ✓ | ✓ | ✓ | ✓ |

## Bug Details

### 1. unnamed

- **Property**: `InsertValid`, `DeleteValid`, `UnionValid`, `InsertPost`, `DeletePost`, `UnionPost`, `InsertModel`, `DeleteModel`, `UnionModel`, `InsertInsert`, `InsertDelete`, `InsertUnion`, `DeleteInsert`, `DeleteDelete`, `DeleteUnion`, `UnionDeleteInsert`, `UnionUnionIdem`, `UnionUnionAssoc`

### 2. delete_4

- **Variant**: `delete_4`
- **Location**: `EtnaLean/BST/Impl.lean:58` (inside `BST.Impl.delete`)
- **Property**: `DeletePost`, `DeleteModel`, `InsertDelete`, `DeleteInsert`, `DeleteDelete`, `DeleteUnion`, `UnionDeleteInsert`
- **Witness(es)**:
  - `((BST.Tree.T (BST.Tree.E) 9 0 (BST.Tree.E)) 0 9)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1)`
  - `(BST.Tree.E 0 1 0)`
  - `(BST.Tree.E 0 1 0)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 8 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) 9 8)`
  - `((BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 4)`
  - `((BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 2)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) BST.Tree.E 1 0)`
- **Invariant violated**: delete k t must return a BST whose bindings are those of t without k; every other binding of t is kept.
- **How the mutation triggers**: Both recursive branches return delete k l (resp. delete k r) without rebuilding the node T _ k' v' _, so deleting a key that is not at the root drops the root and its whole other subtree (e.g. deleting the absent key 1 from T E 0 0 E returns E).

### 3. delete_5

- **Variant**: `delete_5`
- **Location**: `EtnaLean/BST/Impl.lean:64` (inside `BST.Impl.delete`)
- **Property**: `DeletePost`, `DeleteModel`, `DeleteInsert`, `DeleteDelete`, `DeleteUnion`, `UnionDeleteInsert`
- **Witness(es)**:
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 4 0 (BST.Tree.E)) 2 2)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 4 0 (BST.Tree.E)) 2)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E))) 4)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 8 8 0)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 0 0 0)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 6 0 (BST.Tree.E)) 1 6)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 6 0 (BST.Tree.E)) 10 0 (BST.Tree.E)) 6 10)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 5 0 (BST.Tree.E)) 5)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 10 0 (BST.Tree.E)) 10)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) 5 0 (BST.Tree.E)) BST.Tree.E 4 1)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0 (BST.Tree.E)) BST.Tree.E 0 1)`
- **Invariant violated**: delete k t must return a BST whose bindings are those of t without k; every other binding of t is kept.
- **How the mutation triggers**: The two comparisons are swapped: k' < k recurses into the left subtree and k < k' into the right one, so a key that is not at the node is searched for on the wrong side and is not removed; only a key found at the node itself is deleted correctly.

### 4. insert_1

- **Variant**: `insert_1`
- **Location**: `EtnaLean/BST/Impl.lean:29` (inside `BST.Impl.insert`)
- **Property**: `InsertPost`, `InsertModel`, `InsertInsert`, `InsertUnion`, `DeleteInsert`, `UnionDeleteInsert`
- **Witness(es)**:
  - `((BST.Tree.T (BST.Tree.E) 5 0 (BST.Tree.E)) 0 5 0)`
  - `((BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 0 7 0)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 0 0)`
  - `(BST.Tree.E 0 1 0 0)`
  - `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 8 8 0)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 0 0 0)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) BST.Tree.E 1 0)`
- **Invariant violated**: insert k v t must return a BST whose bindings are those of t with k bound to v (added if absent, updated if present); every other binding of t is kept.
- **How the mutation triggers**: On a non-empty tree T l k' v' r, insert ignores l, k', v' and r and returns the singleton T E k v E, so inserting into any non-empty tree discards the existing tree (e.g. inserting key 0 into T E 5 0 E loses key 5).

### 5. insert_2

- **Variant**: `insert_2`
- **Location**: `EtnaLean/BST/Impl.lean:33` (inside `BST.Impl.insert`)
- **Property**: `InsertPost`, `InsertModel`, `InsertInsert`, `InsertDelete`, `InsertUnion`, `DeleteInsert`, `UnionDeleteInsert`
- **Witness(es)**:
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 2 1 1)`
  - `((BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 9 7 1)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)`
  - `(BST.Tree.E 0 1 0 0)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 2 1 0)`
  - `((BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 9 7 0)`
  - `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 1 0)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 1 2 0)`
  - `((BST.Tree.T (BST.Tree.E) 0 1 (BST.Tree.E)) 0 1 0)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) BST.Tree.E 1 0)`
- **Invariant violated**: insert k v t must return a BST whose bindings are those of t with k bound to v (added if absent, updated if present); every other binding of t is kept.
- **How the mutation triggers**: The k' < k branch is missing: whenever k is not below the node's key k', the node is rebuilt as T l k' v r, so a key greater than k' is never inserted into the right subtree: the node keeps key k' but takes the new value v, and the new key is lost.

### 6. insert_3

- **Variant**: `insert_3`
- **Location**: `EtnaLean/BST/Impl.lean:38` (inside `BST.Impl.insert`)
- **Property**: `InsertPost`, `InsertModel`, `InsertInsert`, `InsertDelete`, `InsertUnion`, `UnionDeleteInsert`
- **Witness(es)**:
  - `((BST.Tree.T (BST.Tree.E) 8 0 (BST.Tree.E)) 8 8 1)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 0 0 1)`
  - `((BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2 1)`
  - `((BST.Tree.T (BST.Tree.E) 5 0 (BST.Tree.E)) 5 1)`
  - `(BST.Tree.E 6 6 1 0)`
  - `(BST.Tree.E 6 6 0 1)`
  - `((BST.Tree.T (BST.Tree.E) 8 0 (BST.Tree.E)) 8 8 1)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 0 0 1)`
  - `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2 1)`
  - `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 7 1)`
  - `((BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) BST.Tree.E 4 1)`
  - `((BST.Tree.T (BST.Tree.E) 10 0 (BST.Tree.E)) BST.Tree.E 10 1)`
- **Invariant violated**: insert k v t must return a BST whose bindings are those of t with k bound to v (added if absent, updated if present); every other binding of t is kept.
- **How the mutation triggers**: The equal-key case returns T l k' v' r, keeping the old value v' instead of the new v, so updating a key that is already present is a no-op (e.g. inserting key 8 with value 1 into T E 8 0 E leaves find 8 = some 0).

### 7. union_6

- **Variant**: `union_6`
- **Location**: `EtnaLean/BST/Impl.lean:89` (inside `BST.Impl.union_`)
- **Property**: `UnionValid`, `UnionPost`, `UnionModel`, `InsertUnion`, `DeleteUnion`, `UnionDeleteInsert`, `UnionUnionIdem`, `UnionUnionAssoc`
- **Witness(es)**:
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))`
  - `((BST.Tree.T (BST.Tree.E) 5 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 0)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))`
  - `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 0 0)`
  - `((BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2)`
  - `((BST.Tree.T (BST.Tree.E) 13 0 (BST.Tree.E)) BST.Tree.E 0 0)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) BST.Tree.E 0 0)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)))`
- **Invariant violated**: union l r must return a BST holding the bindings of both trees, with l's value on a key both trees have.
- **How the mutation triggers**: For two non-empty trees, union_ does not split the right tree around the left root's key k: it returns T l k v (T (union_ r l' f') k' v' r'), hanging the right tree's root to the right of k. The result's in-order list is the left tree's followed by the right tree's, so as soon as the right tree has a key at most k the result is not a BST (two singletons with the same key already duplicate it).

### 8. union_7

- **Variant**: `union_7`
- **Location**: `EtnaLean/BST/Impl.lean:94` (inside `BST.Impl.union_`)
- **Property**: `UnionValid`, `UnionPost`, `UnionModel`, `InsertUnion`, `DeleteUnion`, `UnionDeleteInsert`, `UnionUnionAssoc`
- **Witness(es)**:
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 2 0 (BST.Tree.E)))`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) 21 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 4 1 (BST.Tree.E)) 4)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 2 0 (BST.Tree.E)) 0)`
  - `((BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 2 0 (BST.Tree.E)))`
  - `(BST.Tree.E (BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) 0 0)`
  - `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E))) 1 0)`
  - `((BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) 5 0 (BST.Tree.E)) 4)`
  - `((BST.Tree.T (BST.Tree.E) 13 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 18 0 (BST.Tree.E)) 0 0)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) 4 0 (BST.Tree.E)) BST.Tree.E 1 0)`
  - `((BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 12 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)))`
- **Invariant violated**: union l r must return a BST holding the bindings of both trees, with l's value on a key both trees have.
- **How the mutation triggers**: For two non-empty trees: equal root keys merge the subtrees pairwise; when k < k' the right tree is hung to the right of k without splitting it (T l k v (T (union_ r l' f') k' v' r')), so keys of l' below k end up right of k and the result is not a BST; and when k' < k the arguments are swapped, so on a key both trees have the right tree's value wins.

### 9. union_8

- **Variant**: `union_8`
- **Location**: `EtnaLean/BST/Impl.lean:101` (inside `BST.Impl.union_`)
- **Property**: `UnionPost`, `UnionModel`, `InsertUnion`, `DeleteUnion`, `UnionDeleteInsert`, `UnionUnionAssoc`
- **Witness(es)**:
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 7 1 (BST.Tree.E)) 7)`
  - `((BST.Tree.T (BST.Tree.E) 8 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 8 1 (BST.Tree.E))) 8)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 14 0 (BST.Tree.E)) 18 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 18 1 (BST.Tree.E))))`
  - `((BST.Tree.T (BST.Tree.E) 4 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 2 0 (BST.Tree.E)) 2 1)`
  - `(BST.Tree.E (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.T (BST.Tree.E) 7 0 (BST.Tree.E))) 7 1)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.T (BST.Tree.E) 1 1 (BST.Tree.E)) 3 0 (BST.Tree.E)) 4 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 1 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) 4)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.T (BST.Tree.E) 8 0 (BST.Tree.E)) 9 0 (BST.Tree.E)) 10 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.T (BST.Tree.E) 8 1 (BST.Tree.E)) 12 0 (BST.Tree.E)) 9 0)`
  - `((BST.Tree.T (BST.Tree.T (BST.Tree.E) 13 0 (BST.Tree.E)) 14 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 0 0 (BST.Tree.E)) (BST.Tree.T (BST.Tree.E) 14 1 (BST.Tree.E)))`
- **Invariant violated**: union l r must return a BST holding the bindings of both trees, with l's value on a key both trees have.
- **How the mutation triggers**: For two non-empty trees the k < k' case now splits l' around k with below/above, so the result stays a BST, but the k' < k case still swaps the arguments (union_ (T l' k' v' r') (T l k v r) f'), so on a key both trees have the right tree's value wins instead of the left's; the union, insert-union and delete-union laws fail on overlapping keys.
