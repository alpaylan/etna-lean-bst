import EtnaLean.BST.Base
/-!
# ETNA BST: the implementation, with its mutants

A line-by-line port of `workloads/Coq/BST/Src/Impl.v` (github.com/jwshii/etna), with the same
eight mutants. Comparisons `k <? k'` become `k < k'` (decidable `Nat` order).

Mutants are marauders variations (github.com/alpaylan/marauders, Lean syntax, marker `|`).
A variation opens with a comment holding the marker and the variation's name, followed by the
correct code; each variant is a header comment holding the doubled marker and the variant's
name, followed by its code in a block comment opened with the marker; a comment holding a
space and the marker closes the variation. `marauders set` may activate a variant in place.

This file compiles with any one variant active; as committed, the base (correct) code is.
`marauders set --variant <m>` (or etna-cli, before it builds) activates mutant m, and
`marauders reset` restores the base.
-/

namespace BST.Impl
open BST Tree

def insert (k : Nat) (v : Nat) : Tree → Tree
  | E => T E k v E
  | T l k' v' r =>
    /-| insert -/
    if k < k' then T (insert k v l) k' v' r
    else if k' < k then T l k' v' (insert k v r)
    else T l k' v r
    /-|| insert_1 -/
    /-|
    T E k v E
    -/
    /-|| insert_2 -/
    /-|
    if k < k' then T (insert k v l) k' v' r
    else T l k' v r
    -/
    /-|| insert_3 -/
    /-|
    if k < k' then T (insert k v l) k' v' r
    else if k' < k then T l k' v' (insert k v r)
    else T l k' v' r
    -/
    /- |-/

def join : Tree → Tree → Tree
  | E, r => r
  | l, E => l
  | T l k v r, T l' k' v' r' => T l k v (T (join r l') k' v' r')

def delete (k : Nat) : Tree → Tree
  | E => E
  | T l k' v' r =>
    /-| delete -/
    if k < k' then T (delete k l) k' v' r
    else if k' < k then T l k' v' (delete k r)
    else join l r
    /-|| delete_4 -/
    /-|
    if k < k' then delete k l
    else if k' < k then delete k r
    else join l r
    -/
    /-|| delete_5 -/
    /-|
    if k' < k then T (delete k l) k' v' r
    else if k < k' then T l k' v' (delete k r)
    else join l r
    -/
    /- |-/

def below (k : Nat) : Tree → Tree
  | E => E
  | T l k' v r => if k ≤ k' then below k l else T l k' v (below k r)

def above (k : Nat) : Tree → Tree
  | E => E
  | T l k' v r => if k' ≤ k then above k r else T (above k l) k' v r

def union_ (l : Tree) (r : Tree) : Nat → Tree
  | 0 => E
  | f' + 1 =>
    match l, r with
    | E, _ => r
    | _, E => l
    /-| union -/
    | T l k v r, t =>
      T (union_ l (below k t) f') k v (union_ r (above k t) f')
    /-|| union_6 -/
    /-|
    | T l k v r, T l' k' v' r' =>
      T l k v (T (union_ r l' f') k' v' r')
    -/
    /-|| union_7 -/
    /-|
    | T l k v r, T l' k' v' r' =>
      if k = k' then T (union_ l l' f') k v (union_ r r' f')
      else if k < k' then T l k v (T (union_ r l' f') k' v' r')
      else union_ (T l' k' v' r') (T l k v r) f'
    -/
    /-|| union_8 -/
    /-|
    | T l k v r, T l' k' v' r' =>
      if k = k' then T (union_ l l' f') k v (union_ r r' f')
      else if k < k' then T (union_ l (below k l') f') k v
                            (union_ r (T (above k l') k' v' r') f')
      else union_ (T l' k' v' r') (T l k v r) f'
    -/
    /- |-/

def union (l : Tree) (r : Tree) : Tree := union_ l r fuel

def find (k : Nat) : Tree → Option Nat
  | E => none
  | T l k' v' r =>
    if k < k' then find k l
    else if k' < k then find k r
    else some v'

def size : Tree → Nat
  | E => 0
  | T l _ _ r => 1 + size l + size r

end BST.Impl
