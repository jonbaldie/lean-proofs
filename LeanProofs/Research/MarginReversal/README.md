# Saturated margin reversal

Fix `D > 0`. There are `n` groups. In each group, team A has one win in `a` trials and team B has one loss in `b` trials. Both denominators are positive. Each team's total number of trials is `N`. The local lead is at least `1/D` precisely when the cleared-denominator inequality is `D*(a+b) ≥ (D+1)*a*b`.

1. Write `a = x+1` and `b = y+1`. The variables `x` and `y` are the extra trials beyond one per team. `local_rate` proves that the rate inequality holds exactly when one of `x,y` is zero and both are at most `C = D-1`. Thus each group gives extras to at most one team. The proof uses positivity of `D`.
2. `Groups C n s t` represents a finite sequence of `n` such groups, with total extras `s` and `t`. `RateGroups` represents the same sequence using the rate inequality. `rate_groups_iff` proves that the two descriptions agree for positive `D`.
3. `support_counts` assigns each group to a side with room for its extras. The numbers `p` and `q` of assigned groups satisfy `p+q ≤ n`, and the respective totals are at most `p*C` and `q*C`. With `n = 2*k`, one of `p,q` is at most `k`. If both teams have `r` extras, `supported_balanced_bound` gives `r ≤ k*C`.
4. Conversely, `fill` splits any `r ≤ k*C` across `k` slots of capacity `C`. Place one copy of these slots on A's side and a second copy on B's side, giving `2*k` groups. `balanced_feasible` proves the resulting capacity bound is exact.
5. An odd group count leaves one unmatched group. The smaller side still has at most `n / 2` slots, rounded down. The same construction works by giving neither side extras in the unmatched group. `balanced_feasible_any` checks both cases.
6. A wins once per group, for `n` wins overall. B loses once per group, so it wins `N - n` times overall. Since both teams have the same total number of trials, B leads overall by at least `g` wins exactly when `N ≥ 2*n + g`. Use `g ≥ 1` for a strict reversal.
7. Combine the aggregate lower bound with the upper bound on extras. `reversal_budget_interval` says exactly which budgets work: from `2*n + g` through `n + (n / 2)*(D-1)`, inclusive. If the lower bound exceeds the upper, no budget works.
8. For example, take `D = 6`, `n = 3`, `g = 2`, and `N = 8`. The group denominators can be `(6,1)`, `(1,6)`, and `(1,1)`. A leads in each group by at least `1/6` but loses overall by two wins. The Lean example checks feasibility at these parameters.

## Heterogeneous margins after one deletion

[Balanced capacities after one deletion (PDF)](paper/deletion-envelope.pdf) · [LaTeX source](paper/deletion-envelope.tex)

Fix the team assigned to each stratum before deletion. Afterward, allocate up to `Dᵢ - 1` extra trials at each surviving stratum. With capacities sorted in descending order, [`one_deletion_envelope`](Deletion.lean) bounds twice the optimal guaranteed extras between `envelope - subsetGap` and `envelope`. The same file proves sharpness in `one_deletion_envelope_sharp`. [`robust_reversal_certificate`](Recourse.lean) connects the bound to actual integer trial allocations after every one-position deletion. Start with at least two strata to interpret pooled rates after deletion. The paper also proves a continuous fluctuation law, which is not formalized in Lean.

From the repository root, run `lake build LeanProofs.Research.MarginReversal.Recourse` and `python3 LeanProofs/Research/MarginReversal/reproduce.py`.
