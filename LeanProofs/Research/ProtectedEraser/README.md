# Protected eraser forks

The alphabet and reduction rules come from `EraserFork`. A step deletes either two adjacent equal letters or a sandwich `XYX` with `X ≠ Y`. `AdjFrom none source` says that no adjacent letters of the source are equal.

1. For a target letter `X` and an optional previous target letter, choose `Y` distinct from both when a previous letter exists. Three letters suffice, even when the previous letter equals `X`.
2. Encode `X` as `YXYXYX`. Its letters alternate. It starts with `Y` and ends with `X`, so the choice of `Y` also protects the boundary after the preceding block.
3. To erase the block, delete the first `YXY` and then delete the remaining `XYX`. To retain `X`, delete the middle `XYX`, leaving `YYX`, and then delete `YY`.
4. Concatenate the blocks in target order. Induction proves the adjacency condition and lifts each block's reductions through the surrounding context. Thus the source reduces both to the target and to the empty word. Each block has length six, so a target of length `n` has a source of length exactly `6 * n`. This is `protected_fork_length`.
5. A source of length zero or one admits no deletion, so it cannot reach both the empty word and a singleton. For longer sources, reaching either one takes a deletion. A protected source cannot make a pair deletion as its first step. Any first step therefore deletes three letters. Every subsequent step deletes at least two letters.
6. If a source had length below six, the remainder after its first step would have length at most two. A remainder of length at most two can reach the empty word only from length zero or two, and can reach a singleton only from length one. Since both first steps remove three letters from the same source, these conditions cannot both hold. `local_lower_bound` proves that the source has length at least six.
7. `local_six_is_sharp` supplies a six-letter source for every singleton. `local_encoder_lower_bound` applies the same lower bound to every block of any encoder whose individual blocks have both reductions and no adjacent equal letters. This does not assert a global lower bound for encodings of longer targets.

For example, the target `AB` can use `BABABA` for `A` and `CBCBCB` for `B`. Their concatenation has length twelve and has no adjacent equal letters, including at the `A` to `C` boundary. Each block independently erases or retains its target letter.

Run `lake build LeanProofs.Research.ProtectedEraser.Proof` from the repository root to check the proofs.
