# When can triple moves turn one row into another?

**Paper:** [One order for two walls: shortest signed firings in integer boxes (PDF)](paper/box-geodesics.pdf) · [editable TeX](paper/box-geodesics.tex).

**Result.** A move adds `t`, `−2t`, and `t` to three neighboring entries, where `t` can be any integer. One row can reach another exactly when their lengths, totals, and position-weighted totals agree. The position-weighted total multiplies each entry by its position, starting at zero, then adds the products.

1. A move leaves the length alone. Its three changes add to zero, so it also leaves the total alone.
2. At positions `i`, `i+1`, and `i+2`, the weighted changes also add to zero: `i·t − 2(i+1)·t + (i+2)·t = 0`. This proves the three checks are necessary.
3. If the checks pass and at least three entries remain, pick `t` so the first entry matches the target. Since the move preserves both totals, removing the now-matching first entry leaves tails with the same totals and weighted totals. Shifting the tails one position to the left subtracts the same amount from both weighted totals, because the tails have equal totals.
4. Repeat from left to right until at most two entries remain. For two entries, the weighted total fixes the second entry and the ordinary total then fixes the first. For one entry, the ordinary total fixes it; for zero entries, there is nothing left to match.

**Example.** From `[0, 0, 0, 0]`, use `t = 2` on the first triple to get `[2, −4, 2, 0]`. Then use `t = −1` on the last triple to get `[2, −5, 4, −1]`.

[Lean proof: `reachable_iff`](Proof.lean)

## Shortest nonnegative paths with one extra unit

For two nonnegative rows in the same fiber, add one to each entry of both rows. The new rows can be joined by signed **unit** triple moves without going negative. The number of moves is the sum of the absolute values of the unique triple coefficients for the original difference. Even a unit-move path allowed to go negative cannot be shorter.

The proof rounds the straight line between the two coefficient vectors. At a shared half-integer crossing it takes the positive jumps first, then the negative jumps, in increasing site order within each group. This order prevents the one rounding pattern that could put an unbuffered entry below `−1`.

A uniform buffer of zero does not suffice. All four possible first unit moves take `[1, 0, 0, 1]` outside the nonnegative rows, so there is no nonnegative unit-move path to `[0, 1, 1, 0]`. The [prior-work note](PriorWork.md) discusses nonuniform buffers separately.

[Lean proofs: `one_buffer_shortest_path` and `zero_buffer_counterexample`](BufferedShortestPath.lean) · [Comparison with prior work](PriorWork.md)

## Shortest paths with lower and upper bounds

For arbitrary integer rows in the same fiber, take the interval between the two endpoint values at each entry. Enlarge each **interior** interval by one unit on both sides and leave the two end intervals unchanged. There is a shortest signed unit path inside this box. For rows of length at least four, no interior entry can universally be left unpadded on both sides: some compatible endpoints agree there, but every path between them must change that entry at some point.

[Lean: `two_sided_shortest_path`](TwoSided.lean) · [Lean: `locked_interior_obstruction`](HullSharpness.lean) · [Grounded graph theorem and literature comparison (research note)](TwoSidedResearch.md)

## Deciding the graph case

Fix the active vertices and the two margin vectors. Every active component must touch a passive vertex. Assume each active margin is at least its degree minus one, and each passive margin at least half its number of active neighbors, rounded down. Then **one test pair suffices**: start at zero, fire each active vertex once positively, and use the minimally padded box of those endpoints. A shortest path for this pair gives the reference order for *all* signed scripts and qualifying boxes. Failure rules out a universal shortest-path guarantee, not necessarily a path for any particular pair.

The [exact Python implementation](paper/box_paths.py) returns an order or `None` (test-pair obstruction); inputs outside the regime raise `ValueError`, not a theorem verdict. Given an order, `recover_script` returns the unique supported script or `None` for incompatible endpoints. `schedule` streams rational crossing times and signed unit firings. For example, from `paper/`:

```python
from box_paths import common_order, recover_script, schedule

adj = [{1}, {0, 2}, {1, 3}, {2, 4}, {3}]
pad = [0, 1, 1, 1, 0]
order = common_order(adj, {1, 2, 3}, pad, pad)
c = recover_script(adj, order, [0]*5, [3, -5, 0, 3, -1])
print([(v, sign) for _, v, sign in schedule(order, c)])
# [(1, 1), (3, -1), (1, 1), (2, 1), (1, 1)]
```

**Verification.** Run `lake build +LeanProofs.TripleMoves` from the root; from this result's `paper/` run `python3 reproduce.py` and `SOURCE_DATE_EPOCH=0 tectonic --only-cached box-geodesics.tex` (omit `--only-cached` on a first render). The [replay](paper/reproduce.py) compares recognition against legal row prefixes of every permutation on small graphs; it checks signed schedules against the box, endpoint and unrestricted length. It is a finite implementation check, not the graph proof. **Lean now checks the full graph equivalence**, not just the path specialization: [`universalBoxGeodesics_iff_commonOrder` and `universalBoxGeodesics_iff_once`](GraphBox.lean). The proof combines [graph distance and necessity](GraphOrder.lean), a [shortest rounded schedule](GraphSchedule.lean), and [safety of each rounded prefix](GraphSafety.lean) using the [scaled rounding interface](GraphRounding.lean) and [harmonic-star tie lemma](GraphTie.lean). The reduction to classical `st`-numbering, recognition and heap complexities, Python implementation, and literature comparisons are not Lean theorems. [Candidate checks and hashes](paper/VERIFY.md).
