import Lake
open Lake DSL

package «etna-lean-bst» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "2b07cafe303a10f11518c58ab7f6f67503208d73"

/-- The BST workload: the implementation with its marauders mutants (`Impl`), the properties
(`Spec`), the strategies and the runner's workload (`Registry`). -/
@[default_target] lean_lib EtnaLean where
  roots := #[`EtnaLean.BST.Base, `EtnaLean.BST.Props, `EtnaLean.BST.SpecLib, `EtnaLean.BST.Impl,
    `EtnaLean.BST.Spec, `EtnaLean.BST.Strategies, `EtnaLean.BST.Registry]

/-- The ETNA runner: `lake exe etna BST active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna where
  root := `Main

/-- The bug quantification proofs: the per-mutant modules (`Variants/`: `Impl.lean` and
`Spec.lean` with each marauders variant active, side by side, one namespace each), the
correct-code library (`Lib/`), the claims per mutant (`Claims/<m>/`) and the findings about
ETNA's workload. `Claims/*/Axioms.lean` and `Lib/Axioms.lean` are checks run with `lake lean`,
not part of the build. -/
@[default_target] lean_lib BSTProofs where
  roots := #[
    `EtnaLean.BST.Variants.Sf, `EtnaLean.BST.Variants.SpecSf,
    `EtnaLean.BST.Variants.Sb_insert_1, `EtnaLean.BST.Variants.SpecSb_insert_1,
    `EtnaLean.BST.Variants.Sb_insert_2, `EtnaLean.BST.Variants.SpecSb_insert_2,
    `EtnaLean.BST.Variants.Sb_insert_3, `EtnaLean.BST.Variants.SpecSb_insert_3,
    `EtnaLean.BST.Variants.Sb_delete_4, `EtnaLean.BST.Variants.SpecSb_delete_4,
    `EtnaLean.BST.Variants.Sb_delete_5, `EtnaLean.BST.Variants.SpecSb_delete_5,
    `EtnaLean.BST.Variants.Sb_union_6, `EtnaLean.BST.Variants.SpecSb_union_6,
    `EtnaLean.BST.Variants.Sb_union_7, `EtnaLean.BST.Variants.SpecSb_union_7,
    `EtnaLean.BST.Variants.Sb_union_8, `EtnaLean.BST.Variants.SpecSb_union_8,
    `EtnaLean.BST.Lib.AList, `EtnaLean.BST.Lib.Tree, `EtnaLean.BST.Lib.Sf,
    `EtnaLean.BST.Findings, `EtnaLean.BST.Claims.Union6Assoc,
    `EtnaLean.BST.Claims.insert_1.Pred, `EtnaLean.BST.Claims.insert_1.Claims,
    `EtnaLean.BST.Claims.insert_2.Pred, `EtnaLean.BST.Claims.insert_2.Claims,
    `EtnaLean.BST.Claims.insert_3.Pred, `EtnaLean.BST.Claims.insert_3.Claims,
    `EtnaLean.BST.Claims.delete_4.Pred, `EtnaLean.BST.Claims.delete_4.Claims,
    `EtnaLean.BST.Claims.delete_5.Pred, `EtnaLean.BST.Claims.delete_5.Claims,
    `EtnaLean.BST.Claims.union_6.Pred, `EtnaLean.BST.Claims.union_6.Claims,
    `EtnaLean.BST.Claims.union_7.Pred, `EtnaLean.BST.Claims.union_7.Claims,
    `EtnaLean.BST.Claims.union_8.Pred, `EtnaLean.BST.Claims.union_8.Win,
    `EtnaLean.BST.Claims.union_8.Claims]
