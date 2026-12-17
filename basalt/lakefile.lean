import Lake
open Lake DSL

package «etna-lean-bst-basalt» where

require «etna-lean-bst» from ".."

require basalt from git "https://github.com/hgoldstein95/basalt" @ "ffca97ec79534b2f75b50058cfb8655a24416920"

/-- The BST workload's properties under Basalt generators (`BasaltBst.Gen`, `BasaltBst.Props`). -/
@[default_target] lean_lib BasaltBst where
  roots := #[`BasaltBst.Gen, `BasaltBst.Props]

/-- `lake exe etna_basalt BST active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna_basalt where
  root := `BasaltBst.Main
