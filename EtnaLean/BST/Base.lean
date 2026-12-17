/-!
# ETNA BST: the declarations every variant shares

Port of `workloads/Coq/BST/Src/Impl.v` (github.com/jwshii/etna). The tree type is outside
`Impl.lean`, so it is shared by every variant: on the `bug-quantification-proofs` branch, the
correct code (`Sf`) and the mutants (`Sb_<m>`) side by side, so that `Sb.insert x = Sf.insert x`
is well typed.
-/

namespace BST

/-- Binary trees with `Nat` keys and values (`E` is the empty tree). -/
inductive Tree where
  | E
  | T : Tree → Nat → Nat → Tree → Tree
  deriving Repr, DecidableEq, Inhabited

/-- The fuel of `union_`. In Impl.v it is `Axiom fuel : nat. Extract Constant fuel => "100000".`;
here it is a definition with the extracted value (no axiom). -/
def fuel : Nat := 100000

end BST
