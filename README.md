# 17 STM lower bound for the 2×2×2×2 puzzle

The theorem `GodsNumber.STM17.lower_bound` in [`STM17.lean`](STM17.lean)
states that some reachable state of the 2×2×2×2 puzzle needs at least
17 slice turns, with whole-puzzle proper rotations free:

```lean
def LowerBound : Prop := ∃ g : State, ¬STMWithin 16 g.val
```

- [Proof overview](PROOF.md) explains how the bound is proved, step by step.
- [Geometric model](MODEL.md) explains the definitions needed to read the
  theorem. They are collected in [`Model.lean`](STM17/Model.lean).

## The witness

The witness is the state reached from the solved puzzle by the 17 turns

```text
RDBO UR IDBL RF IUBR RDBI UFLI RUFI IR UBLO IDFL UFLO RUBI FU2 UFRI RUBO IDFR
```

in the notation of <https://hypercubing.xyz/notation/>. Undoing them solves it,
and the proof shows that 16 turns are not enough, so its distance is exactly 17.
The theorem `witness_bounds` proves both bounds.

The witness is unusually symmetric, which makes the search smaller:

- Four pieces are in place, and the other twelve are swapped in six pairs.
- Pieces at diagonally opposite corners stay diagonally opposite, and every
  piece stays on its home color when the corners are colored like a
  checkerboard.
- Relabeling the coordinate axes and inverting the state give only 192
  different states.

## Lean source layout

| Path | Contents |
|---|---|
| [`STM17.lean`](STM17.lean) | The public lower-bound theorem and the witness |
| [`STM17/Model.lean`](STM17/Model.lean) | The geometric definition of the puzzle and the metric |
| [`Geometry/`](STM17/Geometry) | Cubie coordinates, symmetries, reference restoration and the metric lemmas |
| [`ReferenceTurns.lean`](STM17/ReferenceTurns.lean) | The 92 turns that fix the reference corner, checked complete |
| [`MeetInMiddle.lean`](STM17/MeetInMiddle.lean) | Splitting a short solution into two halves |
| [`FrameReduction.lean`](STM17/FrameReduction.lean) | Frame images, orbit representatives and coverage of a ball |
| [`Antipodal.lean`](STM17/Antipodal.lean) | Patterns, their canonical forms and the invariance of the witness |
| [`CellEnumeration.lean`](STM17/CellEnumeration.lean), [`CellCatalog.lean`](STM17/CellCatalog.lean) | The compiled list of the 190,707 pattern families and its completeness |
| [`PairKernel.lean`](STM17/PairKernel.lean) | The compiled search |
| [`PairSearch.lean`](STM17/PairSearch.lean) | Soundness of the search and the final reduction |
| [`SearchResult.lean`](STM17/SearchResult.lean) | The evaluated search |
| [`Audit.lean`](Audit.lean) | The statement spelled out and the axiom check |

In the search files, from `Antipodal.lean` to `SearchResult.lean`, `Cell`
means a [family of states](PROOF.md#step-3-splitting-into-families) with a
common pattern, not a side of the puzzle.

## Rebuild from source

Use `lake build` to run the search, check the proof and audit the theorem.
The checkout pins Lean and Mathlib. The search needs a large machine.
A release cache of the compiled proof can be audited without the search.
[Rebuild instructions](REBUILD.md) · [Cached theorem audit](REBUILD.md#audit-with-a-release-cache) ·
[Verification benchmark](BENCHMARK.md)

## What you need to trust

Reducing the search in the Lean kernel is impractical at this scale. The
build evaluates it using Lean's compiled evaluator. Lake generates C from
the Lean search functions, compiles it and links it. When the search
succeeds, `native_decide` records the result as one compiler-backed axiom.
Lean's kernel then checks the mathematical deduction from that result to
the bound.

Trusting the result requires trusting Lean's kernel and its standard
logical axioms (`propext`, `Classical.choice`, and `Quot.sound`), plus the
correctness of native evaluation. That includes Lean's compiler, evaluator
and runtime, and the C toolchain that builds the generated code. The search
reads no data files. The audit checks the final statement and that it depends
on exactly those three axioms and the statement that the search returned
`true`.
[`Audit.lean`](Audit.lean)
