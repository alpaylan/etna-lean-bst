import EtnaLean.BST.Spec
import EtnaLean.BST.Strategies
/-!
# ETNA BST: the workload for the runner

One variant, `active`: the code of `Impl.lean` as it is, the base (correct) code unless
marauders has activated a mutant.
-/

namespace BST

def workload : Etna.Workload where
  name := "BST"
  variants := ["active"]
  strategies := Strategies.strategies.map (·.name)
  tests v s := do
    guard (v == "active")
    let st ← Strategies.strategies.find? (·.name == s)
    pure (Strategies.tests st Spec.props)

end BST
