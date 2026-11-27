# Why matching totals alone does not make a row reachable

**Counterexample.** Take any row of integers with at least two entries. Transfer a nonzero amount `t` from one entry to its right-hand neighbor: subtract `t` from the first and add it to the second. The new row has the same length and total, but you cannot get to it using [triple moves](../TripleMoveReachability/README.md).

1. Subtracting and adding the same amount leaves the ordinary total alone. The transfer also leaves the number of entries alone.
2. In the position-weighted total, a transfer from position `i` to position `i+1` subtracts `i·t` and adds `(i+1)·t`. The difference is `t`, which is not zero.
3. Every triple move preserves the position-weighted total. So no number of triple moves can reproduce the transfer, no matter where in the row it happened.

**Example.** Transferring `−7` from the second entry of `[5, 0, 0, 3]` to the third gives `[5, 7, −7, 3]`. Both totals are `8`, but the weighted totals are `9` and `2`.

[Lean proof: `adjacent_transfer_counterexample`](Proof.lean)
