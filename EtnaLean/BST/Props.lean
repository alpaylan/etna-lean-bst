import EtnaLean.BST.Base
/-!
# ETNA BST: the properties of one variant, as a record

`Spec.props` is the record over the active code of `Impl.lean`, so the strategies' tests are
written once, independently of the variant.
-/

namespace BST

structure Props where
  InsertValid : Tree → Nat → Nat → Option Bool
  DeleteValid : Tree → Nat → Option Bool
  UnionValid : Tree → Tree → Option Bool
  InsertPost : Tree → Nat → Nat → Nat → Option Bool
  DeletePost : Tree → Nat → Nat → Option Bool
  UnionPost : Tree → Tree → Nat → Option Bool
  InsertModel : Tree → Nat → Nat → Option Bool
  DeleteModel : Tree → Nat → Option Bool
  UnionModel : Tree → Tree → Option Bool
  InsertInsert : Tree → Nat → Nat → Nat → Nat → Option Bool
  InsertDelete : Tree → Nat → Nat → Nat → Option Bool
  InsertUnion : Tree → Tree → Nat → Nat → Option Bool
  DeleteInsert : Tree → Nat → Nat → Nat → Option Bool
  DeleteDelete : Tree → Nat → Nat → Option Bool
  DeleteUnion : Tree → Tree → Nat → Option Bool
  UnionDeleteInsert : Tree → Tree → Nat → Nat → Option Bool
  UnionUnionIdem : Tree → Option Bool
  UnionUnionAssoc : Tree → Tree → Tree → Option Bool

end BST
