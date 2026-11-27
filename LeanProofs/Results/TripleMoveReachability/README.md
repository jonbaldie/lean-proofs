# When can triple moves turn one row into another?

**Result.** A move adds `t`, `−2t`, and `t` to three neighboring entries, where `t` can be any integer. One row can reach another exactly when their lengths, totals, and position-weighted totals agree. The position-weighted total multiplies each entry by its position, starting at zero, then adds the products.

1. A move leaves the length alone. Its three changes add to zero, so it also leaves the total alone.
2. At positions `i`, `i+1`, and `i+2`, the weighted changes also add to zero: `i·t − 2(i+1)·t + (i+2)·t = 0`. This proves the three checks are necessary.
3. If the checks pass and at least three entries remain, pick `t` so the first entry matches the target. Since the move preserves both totals, removing the now-matching first entry leaves tails with the same totals and weighted totals. Shifting the tails one position to the left subtracts the same amount from both weighted totals, because the tails have equal totals.
4. Repeat from left to right until at most two entries remain. For two entries, the weighted total fixes the second entry and the ordinary total then fixes the first. For one entry, the ordinary total fixes it; for zero entries, there is nothing left to match.

**Example.** From `[0, 0, 0, 0]`, use `t = 2` on the first triple to get `[2, −4, 2, 0]`. Then use `t = −1` on the last triple to get `[2, −5, 4, −1]`.

[Lean proof: `reachable_iff`](Proof.lean)
