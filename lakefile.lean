import Lake
open Lake DSL

package «etna-lean-bst» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "f72e65236e8881ec5813c2615525ee85e03bdfa0"

/-- The BST workload: the implementation with its marauders mutants (`Impl`), the properties
(`Spec`), the strategies and the runner's workload (`Registry`). -/
@[default_target] lean_lib EtnaLean where
  roots := #[`EtnaLean.BST.Base, `EtnaLean.BST.Props, `EtnaLean.BST.SpecLib, `EtnaLean.BST.Impl,
    `EtnaLean.BST.Spec, `EtnaLean.BST.Strategies, `EtnaLean.BST.Registry]

/-- The ETNA runner: `lake exe etna BST active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna where
  root := `Main
