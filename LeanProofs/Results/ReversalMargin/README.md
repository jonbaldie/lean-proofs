# How large can a reversal of two winning rates get?

1. Each team makes `N` attempts, split between two groups. Both teams make at least one attempt in each group. Team A succeeds at a higher rate in each group, but Team B has more successes overall.
2. Team B can have at least `g` more successes overall, for positive `g`, exactly when `g + 4 ≤ N`. The theorem is `reversal_iff`.
3. A must have at least one success in each group. B must have at least one failure in each group. Thus A has at least two successes and B has at most `N - 2`, so B's margin is at most `N - 4`.
4. To attain that margin, give A results `1/1` and `1/(N - 1)`. Give B results `(N - 2)/(N - 1)` and `0/1` in the corresponding groups. A wins both rate comparisons, while B has `N - 4` more successes.
5. For example, with `N = 5`, A has rates `1/1` and `1/4`, while B has rates `3/4` and `0/1`. B wins overall by one success.

[Lean proof: `reversal_iff`](Proof.lean)

## Prescribed local leads

Now allow any number `n` of strata and require A to lead by at least `1/D` in each. The trial allocation and the integer win counts are both free. With `R = N - n`, assigning `m` strata to one team costs that team `ceil(max(0, R - m*(D-1))/D)` beyond the baseline cost. `split_iff` gives the exact test for a positive pooled margin: some split `m, n-m` must fit both extra costs and `2*n + g` within `N`.

`singleton_iff` shows that in each stratum the team with fewer trials can be given one trial without reducing the attainable pooled margin. A balanced split loses at most one pooled win. The four-stratum family in the paper shows that the loss can occur.

[Paper (PDF)](paper/reversal-capacity.pdf) · [LaTeX source](paper/reversal-capacity.tex) · [Lean proof](Capacity.lean) · [Finite cross-check](reproduce.py)
