# BST: bug quantification proofs

This branch adds the proofs to the `main` workload: for each of the 8 mutants, a blind
predicate `b` (which inputs trigger the bug) and the claims about it, proved in Lean over the
workload code itself, trusting nothing beyond Lean's kernel. Part of
[Ephyra](https://github.com/datadog-labs/ephyra)'s bug quantification work.

```
EtnaLean/BST/Gen/              the per-mutant modules the claims import: Sf, Sb_<m>, SpecSf, SpecSb_<m>
EtnaLean/BST/Lib/              the correct-code library (Sf satisfies every property on valid inputs)
EtnaLean/BST/Claims/<m>/       Pred.lean (the blind predicate), Claims.lean, CLAIMS.md, Axioms.lean
EtnaLean/BST/Claims/Union6Assoc.lean   union_6 satisfies UnionUnionAssoc
EtnaLean/BST/Findings.lean     defects found in the ETNA workload itself
axioms.txt                     #print axioms of every main theorem
```

The `Gen/` modules are the marauders variants of `Impl.lean` expanded one per namespace (copied
from the monorepo port, whose generator their header lines name).

Build and check, from the repo root:

```
lake build                                       # the workload and the BSTProofs library
lake lean EtnaLean/BST/Claims/<m>/Axioms.lean    # and EtnaLean/BST/Lib/Axioms.lean
```

(`lake lean`, not `lake env lean`: the modules of etna-lean-lib and of this package share the
root `EtnaLean`, and plain `lean` takes every `EtnaLean.*` olean from the first search-path
entry that has an `EtnaLean/` directory.)

## Blind predicates and claims

Blind predicates (protocol v2 in Lean; packets with no fixed code in them). There is one fresh
author per mutant, run as a fresh-context subagent. A scan of all tool calls in the 8 sessions
found no access outside the packet. No-simulation audit: every `member` is I (input facts and
reference functions) or M (`insert_2`'s left-spine floor, `union_8`'s search paths); none calls,
copies or replays the buggy code.

Claims, in `EtnaLean/BST/Claims/<m>/` (`CLAIMS.md` per mutant).
The predicate is imported verbatim, and is byte-identical to the packet.
Fix correctness comes from the correct-code library `EtnaLean/BST/Lib/` (Sf satisfies every
property on valid inputs, with `size t1 < fuel` for union).

| mutant | b (checker) | BS | FC | FS | FS quantified |
|---|---|---|---|---|---|
| insert_1 | exact | PROVED | PROVED | PROVED | footprint = b exactly |
| insert_2 | exact | PROVED | PROVED | PROVED | footprint = b exactly |
| insert_3 | exact | PROVED | PROVED | PROVED | |
| delete_4 | exact | PROVED | PROVED | PROVED | |
| delete_5 | exact | PROVED | PROVED | PROVED | footprint = b exactly |
| union_6 | exact | RESTRICTED (`size t1 < fuel`); REFUTED without | RESTRICTED; REFUTED without | REFUTED | α = toList with factoring lemma; exact footprint, ¬r ∖ b = shape-only changes |
| union_7 | partial (81%) | RESTRICTED (`size t1 + size t2 < fuel`); REFUTED without | RESTRICTED; REFUTED without | REFUTED | exact footprint; ¬r ∖ b splits into predicate incompleteness and shape-only collateral (witness for each) |
| union_8 | partial (91%) | PROVED (any fuel) | RESTRICTED; REFUTED without | REFUTED | exact footprint (`noSwap`, **flagged: control-flow shadow**); ¬r ∖ b has both kinds; no projection can exist (witness) |

Theorems checked by `#print axioms` (the mutant's `Axioms.lean`): insert_1 4, insert_2 4,
insert_3 3, delete_4 3, delete_5 4, union_6 14, union_7 12, union_8 9; the library
(`Lib/Axioms.lean`) 29; with the 7 `Findings` witnesses and `unionUnionAssoc_holds`, 90 in all.

### Exact vs partial b

Headline numbers and general conclusions cover the **exact-`b` scenarios only**; partial-`b`
scenarios are reported separately as the boundary of non-simulating input-level quantification.

- Exact `b`: `insert_1..3`, `delete_4..5`, `union_6`.
- Partial `b`: `union_7`, `union_8` (recursive tree-merge interleaving).

### Audit of the union predicates and footprints

- **`union_6`**: both `b` (`!keysSeparated`) and the footprint `Agree` (non-recursive) are pure
  input facts. Genuinely quantifiable.
- **`union_7`**: `b` (`rootsCross`) is a clean depth-1 input fact and honestly stops at partial
  (81%): the remaining 19% fail inside recursive calls and cannot be captured without replaying
  `union_`. The footprint `agree` recurses only through equal roots (no `below`/`above`).
- **`union_8`**: `b` does not call `union_` or `P` and stops at partial (91%), but its path-shape
  conditions (`rightTurnShape` / `leftTurnShape`) are heavily mechanism-engineered. The footprint
  `noSwap` **violates no-simulation**: it calls `Sf.below`/`Sf.above` along `Sf.union_`'s own
  recursion to test whether execution ever hits the changed `k > k'` arm. Proving `¬noSwap → Sb ≠
  Sf` is non-trivial (not a tautology), so the theorem stands, but it is a control-flow
  reachability footprint, not a pure input description.

### Findings from the claims

- **Fuel.** ETNA's `union` runs on a fuel of 100000. Without a bound on the input size, the
  *correct* union fails UnionPost (a witness of height fuel+1). Two blind predicates (union_6,
  union_7) are then unsound: the nodes lost when the fuel runs out can be exactly the duplicated
  ones. union_6's author raised this as an open question, and its prover settled it. The
  witnesses have about 10^5 nodes and are proved over symbolic spines, not by `decide`.
- **Exact b gives exact footprints.** For the insert/delete mutants with exact b, the fix
  changes the output exactly on b. For the union mutants, the fix also changes shapes outside b,
  which P cannot see (factoring lemma), and the partial b leave real misses.

## Findings about ETNA's BST workload

1. **The Coq metamorphic properties compare trees by shape.** Spec.v uses `tree_eqb`; the
   Haskell original uses `=~=` (equal in-order bindings). Under `tree_eqb`, 7 of the 9 metamorphic
   properties fail on the *correct* code, and ETNA's Coq experiments use them as tasks, so a
   reported find can be a false positive. `BST/Findings.lean` has one valid witness per property:
   the Coq form fails on `Sf` and the binding form passes (`decide`, axioms `[propext]`). The port
   uses the Haskell equivalence.
2. **`union_6` / UnionUnionAssoc cannot be found.** `union_6` concatenates in-order lists, so
   associativity holds up to bindings: `BST/Claims/Union6Assoc.lean`, `unionUnionAssoc_holds`
   (every input whose sizes sum below the fuel; axioms `[propext, Quot.sound]`). Tested too:
   0 failures in 2.4·10^7 bespoke tests.

## Checks

`lake build` clean (no warnings). The 9 `Axioms.lean` files print 82 theorems, and the
`Findings` witnesses and `unionUnionAssoc_holds` 8 more, all within
`{propext, Classical.choice, Quot.sound}` (`axioms.txt`). No
sorry/admit/native_decide/bv_decide/axiom/opaque/implemented_by/extern in any Lean source.
Size: library 867 lines, claims 2,990 lines (`Claims.lean` and `Win.lean`).
