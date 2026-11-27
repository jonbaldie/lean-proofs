# How large can a reversal of two winning rates get?

1. Each team makes `N` attempts, split between two groups. Both teams make at least one attempt in each group. Team A succeeds at a higher rate in each group, but Team B has more successes overall.
2. Team B can have at least `g` more successes overall, for positive `g`, exactly when `g + 4 ≤ N`. The theorem is `reversal_iff`.
3. A must have at least one success in each group. B must have at least one failure in each group. Thus A has at least two successes and B has at most `N - 2`, so B's margin is at most `N - 4`.
4. To attain that margin, give A results `1/1` and `1/(N - 1)`. Give B results `(N - 2)/(N - 1)` and `0/1` in the corresponding groups. A wins both rate comparisons, while B has `N - 4` more successes.
5. For example, with `N = 5`, A has rates `1/1` and `1/4`, while B has rates `3/4` and `0/1`. B wins overall by one success.

[Lean proof: `reversal_iff`](Proof.lean)
