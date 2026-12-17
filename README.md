# etna-lean-bst

BST property-based testing workload for
[Etna](https://github.com/alpaylan/etna-cli) (Lean 4).

ETNA's classic binary search tree workload, ported to native Lean 4 (no extraction): an
implementation of insert, delete and union over `Nat`-keyed trees, 8 mutants, 18 properties and
2 generator strategies. Source: github.com/jwshii/etna, `workloads/Coq/BST` (line-by-line port)
and `workloads/Haskell/BST` (where the Coq workload deviates from the original). Two more
strategies, in the `basalt/` subpackage, run the same properties under Basalt generators.

Depends on [etna-lean-lib](https://github.com/alpaylan/etna-lean-lib) (the property notation,
the seeded test loop and the runner; it brings
[Plausible](https://github.com/leanprover-community/plausible)) via a Lake git dependency.
Lean `v4.36.0`. Part of [Ephyra](https://github.com/datadog-labs/ephyra)'s bug quantification
work.

## Usage

```
etna experiment create my-exp
etna workload add https://github.com/alpaylan/etna-lean-bst
```

By hand:

```
lake build
lake exe etna list
lake exe etna BST active <property|all> <strategy> [--seed N] [--size N] [--attempts N] [--shrink] [--shrink-steps N]
```

One JSON line per (property, strategy) run, on stdout: `variant`, `property`,
`strategy`, `seed`, `size`, `attempts`, `tests`, `discards`, `gen_errors`, `status`, `foundbug`,
`time_s`, `counterexample` (the inputs' `repr`s in the test's argument order, or `null`). `status`
is etna-cli's: `FoundBug` (a counterexample), `GaveUp` (every attempt discarded) or `Passed`. A
run is deterministic in its seed, size and attempt budget. Defaults: `--seed 0 --size 10
--attempts 200000`.

`--shrink` adds a `shrunk` field to a failing run: the counterexample after greedy shrinking
(etna-lean-lib's, over Plausible's `Shrinkable`; the trees' shrinker is derived), at most
`--shrink-steps` steps (default 10000). It is a failing input by construction; the run's
generation, `tests` and `counterexample` are the same as without `--shrink`.

### Mutants and the `active` variant

The mutants are [marauders](https://github.com/alpaylan/marauders) variations in
`EtnaLean/BST/Impl.lean`, in marauders' Lean syntax (mutation marker `|`):

```lean
    /-| insert -/
    if k < k' then T (insert k v l) k' v' r
    ...
    /-|| insert_1 -/
    /-|
    T E k v E
    -/
    ...
    /- |-/
```

The workload has a single runner variant, `active`: the code of `Impl.lean` as it currently is.
As committed that is the correct code; to run a mutant, activate it first and rebuild:

```
marauders set --variant insert_1     # or: etna-cli, which runs reset_all + set_variant
lake build
lake exe etna BST active InsertPost bespoke
marauders reset
```

etna-cli does exactly this: it resets every variation, activates the task's mutation, runs the
build steps (`lake build`) and then the `solve` capability (`lake exe etna BST active ${property}
${strategy} --seed ${seed}`). The JSON line's `variant` is therefore always `"active"`; which
mutant was active is recorded by etna-cli (the task's `mutations`). The Lean marauders syntax
needs marauders built from GitHub (`cargo install --git https://github.com/alpaylan/marauders`);
the crates.io release 0.0.13 does not know Lean yet.

## Strategies

- `bespoke`: `BespokeGenerator.v`'s `gen_bst 5 0 40`, which generates BSTs only.
- `typeBased`: `TypeBasedGenerator.v`, a derived generator (Plausible's `deriving Arbitrary`).

In both, every `nat` argument is QuickChick's `arbitrary`: uniform in `[0, size]`.

`basaltDirect` and `basaltByInsertion` are Basalt generators, in the `basalt/` subpackage
([Basalt strategies](#basalt-strategies)).

## Properties

18 properties of `workloads/Coq/BST/Src/Spec.v` (`EtnaLean/BST/Spec.lean`): validity
(`InsertValid`, `DeleteValid`, `UnionValid`), postconditions (`InsertPost`, `DeletePost`,
`UnionPost`), model-based (`InsertModel`, `DeleteModel`, `UnionModel`) and metamorphic
(`InsertInsert`, `InsertDelete`, `InsertUnion`, `DeleteInsert`, `DeleteDelete`, `DeleteUnion`,
`UnionDeleteInsert`, `UnionUnionIdem`, `UnionUnionAssoc`). A property returns `Option Bool`:
`none` is a discard. The metamorphic properties compare trees by bindings, as the Haskell
workload does (below).

## Mutations

`insert_1`, `insert_2`, `insert_3`, `delete_4`, `delete_5`, `union_6`, `union_7`, `union_8`
(those of `workloads/Coq/BST/Src/Impl.v`).

## Campaign results

`results/bst-seed0.jsonl`: every (variant, property, strategy), seed 0, size 10, 10^5 attempts
per run (the variant field there is the mutant's name: the campaign ran on the per-mutant
modules of the monorepo port; the campaign predates the `status` field). `etna.toml` lists, per
mutation, the properties the campaign found, with the distinct shrunk witnesses of the strategies that
found it: the shrunk counterexample of that seed-0 campaign row (the row rerun with the mutant activated, same
seed, size and attempts, plus `--shrink`; the runner's `repr`s with whitespace collapsed, each
non-atomic argument in parentheses, in argument order).

`etna.toml` starts with a baseline group (`mutations = []`, all 18 properties, no witnesses), so
etna-cli runs the correct code too. Each mutation group has a `[tasks.injection]` block (`kind =
"marauders"`, the line of the variant's header in `EtnaLean/BST/Impl.lean` and the function it is
in) and a `[tasks.bug]` block (the invariant the mutant breaks, and how). The `union_6` group also
lists `UnionUnionAssoc` with `inactive = true` and the reason (finding 2 below), so etna-cli
skips it: the 52 found tasks and that inactive one are ETNA's 53.

- Correct code `Sf`: no failure on any property under either strategy.
- Campaign `results/bst-seed0.jsonl` (seed 0, 10^5 attempts per run): **52 of ETNA's 53 BST tasks
  found**, and no failure outside the task list. The one miss cannot be found (below); `etna.toml`
  keeps it as an inactive task.

## Basalt strategies

Two more strategies, `basaltDirect` and `basaltByInsertion`, run the same 18 properties (the active
`Impl.lean`'s `Spec.props`, called, not copied) under [Basalt](https://github.com/hgoldstein95/basalt)
(commit `ffca97ec79534b2f75b50058cfb8655a24416920`), a library of random generators for PBT.

**Packaging.** Basalt requires Mathlib (`v4.36.0`) and SplitMix, so it lives in its own Lake package,
`basalt/` (`basalt/lakefile.lean`, its own `lake-manifest.json`): it requires this workload
(`require «etna-lean-bst» from ".."`, which brings etna-lean-lib) and Basalt. The root package does
not depend on it and stays Mathlib-free. There is one Plausible in `basalt/`: etna-lean-lib's
(`v4.36.0`) and Mathlib `v4.36.0`'s (`main`) are the same commit, `054b228`, so nothing is overridden.

**Generators** (`basalt/BasaltBst/Gen.lean`) are ported from Michael Hicks' Lean + Basalt BST
workload, [mwhicks1/etna-lean-bst-basalt](https://github.com/mwhicks1/etna-lean-bst-basalt) at commit
`918e11b` (`Bst/Gen.lean`), to this workload's `Tree`. Neither that repository nor this one has a
license file; the header of `Gen.lean` names the source too.

- `basaltDirect`: `Tree.genDirect 0 20`: a leaf or (weight 1 each) a node with a key in `[lo, hi]`, a
  value in `[0, 99]` and subtrees over `[lo, k - 1]` and `[k + 1, hi]`. `k - 1` is `Nat` subtraction,
  so for `k = 0` the left subtree may repeat key 0: about 8% of the base runs' inputs are not BSTs and
  are discarded.
- `basaltByInsertion`: `Tree.genByInsertion 0 20`: Basalt's `listOf` key-value pairs (keys in
  `[0, 20]`, values in `[0, 99]`) inserted into `E` with `genInsert`, a generator-only copy of the
  correct `insert` that marauders does not mutate. The original inserts with the implementation under
  test; here, as in this workload's other generators, the input distribution does not depend on the
  active mutant.

Each property draws its arguments in its argument order, the trees from the generator and every `Nat`
uniform in `[0, 10]` (`chooseNat 0 10`, as the Plausible strategies' `Gen.chooseNat` at the default
size), then `assume`s on `none` and `check`s on `some b` (`basalt/BasaltBst/Props.lean`).

**Running.** When running standalone, fetch Mathlib's build cache in `basalt/` once before the first Basalt
build (under etna-cli the setup step does it, below); without it Lake builds Mathlib from source:

```
cd basalt
lake exe cache get
lake build
lake exe etna_basalt BST active <property|all> <basaltDirect|basaltByInsertion> [--seed N] [--attempts N]
```

The JSON line is the root runner's. A run tests the Basalt property at its `IO` interpretation
(SplitMix), the generator reseeded with `SplitMix.ofSeed seed` before each property, so it is deterministic in its
seed and attempt budget. It makes at most `--attempts` attempts (discards included, default 200000) or
stops at the first failure, as the root runner does. `size` is always 10, `gen_errors` always 0
(a Basalt draw cannot fail), and there is no `--shrink`.

`steps.json` keys its setup, build and solve steps on the strategy (a `Match` over the tags
`plausible` and `basalt`). For a Basalt strategy, setup fetches Mathlib's cache in `basalt/` once per
workload checkout (`"once": true`) and the build runs `lake build` at the root and then in `basalt/`;
for a Plausible strategy both are no-ops beyond the root `lake build`, so a Plausible experiment never
downloads or builds Mathlib. etna-cli builds before each task whose strategy needs a different build
than the last one, so Basalt is built outside the timed solve. Solve runs `lake exe etna ...` at the
root or `lake exe etna_basalt ...` in `basalt/`. This needs an etna-cli with strategy-keyed builds
(alpaylan/etna-cli#87, after 0.2.0; 0.2.0 rejects a `Match` on the strategy in build steps).

**Results.** `results/bst-basalt-seed0.jsonl`: every (variant, property, Basalt strategy), seed 0,
10^5 attempts per run (the `variant` field there is the activated mutant, `Sf` for the base code, as in
`results/bst-seed0.jsonl`).

- Base code: all 36 runs `Passed` (no `GaveUp`).
- Under each of the two strategies, the failures found are exactly the 52 (mutation, property) pairs of
  `etna.toml`'s task list: none missing, none extra (and `union_6` / UnionUnionAssoc is not found
  either). Median tests to the failure: 12 (`basaltDirect`) and 11 (`basaltByInsertion`); the most
  is 2516 (`union_8` / UnionPost under `basaltByInsertion`).

## Findings about ETNA's BST workload

1. **The Coq metamorphic properties compare trees by shape.** Spec.v uses `tree_eqb`; the
   Haskell original uses `=~=` (equal in-order bindings). Under `tree_eqb`, 7 of the 9 metamorphic
   properties fail on the *correct* code, and ETNA's Coq experiments use them as tasks, so a
   reported find can be a false positive. The port uses the Haskell equivalence.
2. **`union_6` / UnionUnionAssoc cannot be found.** `union_6` concatenates in-order lists, so
   associativity holds up to bindings (proved for every input whose sizes sum below the fuel).
   Tested too: 0 failures in 2.4·10^7 bespoke tests.

The Lean witnesses for (1) (one valid witness per property: the Coq form fails on the correct
code and the binding form passes) and the proof for (2) are on the
[`bug-quantification-proofs`](https://github.com/alpaylan/etna-lean-bst/tree/bug-quantification-proofs)
branch, with the bug quantification claims for every mutant.

## Layout

```
EtnaLean/BST/Base.lean        the tree type and the fuel (shared by every variant)
EtnaLean/BST/Impl.lean        the implementation, mutants as marauders variations
EtnaLean/BST/SpecLib.lean     reference functions of the properties (keys, isBST, toList, model)
EtnaLean/BST/Props.lean       the properties' record type
EtnaLean/BST/Spec.lean        the properties over the active code, and `props`
EtnaLean/BST/Strategies.lean  generator strategies and the property tests
EtnaLean/BST/Registry.lean    the workload for the runner (variant `active`)
Main.lean                     the runner (`Etna.runMain`, from etna-lean-lib)
etna.toml, marauder.toml, steps.json   the Etna workload description
results/bst-seed0.jsonl       the campaign
basalt/                       the Basalt strategies (a separate Lake package; "Basalt strategies")
  BasaltBst/Gen.lean          the ported generators
  BasaltBst/Props.lean        the properties as Basalt properties
  BasaltBst/Main.lean         the runner `etna_basalt`
results/bst-basalt-seed0.jsonl   the Basalt strategies' campaign
```

## Open questions

- **Attempt budget vs timeout.** `solve` uses the runner's default budget (200000 attempts) and
  relies on etna-cli's timeout to stop a run; the runner prints its line only at the end, so a
  run killed by the timeout records no counts.
- **No `sample` capability.** The runner has no sampler mode.
