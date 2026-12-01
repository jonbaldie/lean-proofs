# Why matching totals alone does not make a row reachable

**Counterexample.** Take any row of integers with at least two entries. Transfer a nonzero amount `t` from one entry to its right-hand neighbor: subtract `t` from the first and add it to the second. The new row has the same length and total, but you cannot get to it using [triple moves](../TripleMoveReachability/README.md).

1. Subtracting and adding the same amount leaves the ordinary total alone. The transfer also leaves the number of entries alone.
2. In the position-weighted total, a transfer from position `i` to position `i+1` subtracts `i·t` and adds `(i+1)·t`. The difference is `t`, which is not zero.
3. Every triple move preserves the position-weighted total. So no number of triple moves can reproduce the transfer, no matter where in the row it happened.

**Example.** Transferring `−7` from the second entry of `[5, 0, 0, 3]` to the third gives `[5, 7, −7, 3]`. Both totals are `8`, but the weighted totals are `9` and `2`.

[Lean proof: `adjacent_transfer_counterexample`](Proof.lean)

## The price of preview

The obstruction forces paid adjacent transfers but does not say where to pay for them. Give each triple site a cap and each cut a known positive price. A planner settles the cuts in order with `h` future cut discrepancies visible. For a repair that could start at cut `j` and must finish by `i`, compare the cheapest price from `max(j, i−h)` through `i` with the price at `j`. The largest such ratio is exactly the worst-case cost of limited preview.

- [Illustrated paper (PDF)](paper/price-of-preview.pdf) and [LaTeX source](paper/price-of-preview.tex).
- [Lean exact criterion for every preview length](Lookahead.lean), [cut-plan reduction](Cuts.lean), and [matching lower bound](Preview.lean). Lean 4.36.0 checks the deterministic result for integer prices; the paper also treats real prices, randomization, and fixed capacity profiles.
- [Lean worked example](Example.lean). Run `lake build LeanProofs.TripleMoves` to check the adjacent-transfer modules with the pinned toolchain.
- Run `python3 LeanProofs/Results/AdjacentTransfer/reproduce.py` to recompute the example and exhaust the small row instances against independent enumeration of triple amplitudes.
