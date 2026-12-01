# How short can a protected erasing fork be?

[Illustrated paper (PDF)](paper/protected-eraser.pdf) · [LaTeX source](paper/protected-eraser.tex)

The source must have no equal neighbors and must reduce both to the chosen target and to the empty word. The two reductions need not agree. Write $F(t)$ for the minimum source length, and $r(t)$ for the number of equal adjacent pairs in the target.

| Result | Exact scope | Lean |
| --- | --- | --- |
| Worst target of length $n\ge3$ | $4n-3$, attained only by constant targets | [`worst_budget_iff`, `maximal_target_iff`](Extremes.lean) |
| Worst nonconstant target of length $n\ge3$ | $4n-6$, attained by $A^{n-1}B$ | [`worst_nonconstant_budget_iff`](Extremes.lean) |
| Targets using at most two letters | $F(t)=|t|+3r(t)$ except for singletons (6), distinct pairs (5), and alternating length-four targets (7) | [`binary_optimal`](Binary.lean) |
| Run inflation on any target | Duplicating one occurrence adds at most four to $F$, and adds exactly four to the gap lower bound. Thus expansions of a protected, erasable skeleton of length $k$ have exact cost $4n-3k$ at expanded length $n$. | [`Fits.duplicate`, `RunInflation.erasable_skeleton_optimal`](Inflation.lean) |

All targets at lengths zero, one, and two have costs 0, 6, and 5, respectively. The minimum is for one prescribed target at a time; the [universal-source problem](../UniversalEraser/README.md) requires the same source for all targets. No formula for arbitrary three-letter targets is claimed.

### Original construction and local optimality

The alphabet and reduction rules come from `EraserFork`. A step deletes either two adjacent equal letters or a sandwich `XYX` with `X ≠ Y`. `AdjFrom none source` says that no adjacent letters of the source are equal.

1. For a target letter `X` and an optional previous target letter, choose `Y` distinct from both when a previous letter exists. Three letters suffice, even when the previous letter equals `X`.
2. Encode `X` as `YXYXYX`. Its letters alternate. It starts with `Y` and ends with `X`, so the choice of `Y` also protects the boundary after the preceding block.
3. To erase the block, delete the first `YXY` and then delete the remaining `XYX`. To retain `X`, delete the middle `XYX`, leaving `YYX`, and then delete `YY`.
4. Concatenate the blocks in target order. Induction proves the adjacency condition and lifts each block's reductions through the surrounding context. Thus the source reduces both to the target and to the empty word. Each block has length six, so a target of length `n` has a source of length exactly `6 * n`. This is `protected_fork_length`.
5. A source of length zero or one admits no deletion, so it cannot reach both the empty word and a singleton. For longer sources, reaching either one takes a deletion. A protected source cannot make a pair deletion as its first step. Any first step therefore deletes three letters. Every subsequent step deletes at least two letters.
6. If a source had length below six, the remainder after its first step would have length at most two. A remainder of length at most two can reach the empty word only from length zero or two, and can reach a singleton only from length one. Since both first steps remove three letters from the same source, these conditions cannot both hold. `local_lower_bound` proves that the source has length at least six.
7. `local_six_is_sharp` supplies a six-letter source for every singleton. `local_encoder_lower_bound` applies the same lower bound to every block of any encoder whose individual blocks have both reductions and no adjacent equal letters. This does not assert a global lower bound for encodings of longer targets.

For example, the target `AB` can use `BABABA` for `A` and `CBCBCB` for `B`. Their concatenation has length twelve and has no adjacent equal letters, including at the `A` to `C` boundary. Each block independently erases or retains its target letter.

### Reproduce

From the repository root, with the pinned Lean 4.36.0 toolchain:

```sh
lake build LeanProofs.Research.ProtectedEraser.Extremes LeanProofs.Research.ProtectedEraser.Inflation
lake env lean LeanProofs/Research/ProtectedEraser/Audit.lean
mkdir -p .lake/paper-qa
SOURCE_DATE_EPOCH=0 tectonic --keep-logs --outdir .lake/paper-qa \
  LeanProofs/Research/ProtectedEraser/paper/protected-eraser.tex
```
