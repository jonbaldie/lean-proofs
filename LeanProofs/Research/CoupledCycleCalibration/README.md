# Coupled cycle calibration

[Illustrated paper (PDF)](paper/shared-repairs.pdf) · [LaTeX source](paper/shared-repairs.tex)

## Shared repairs

A repair arc uses one amount at both endpoints. It subtracts the amount from the tail's moment and adds the gain times that amount to the head's moment. Each vertex must still close at the same unknown integer slope.

- [SharedRepairs.lean](SharedRepairs.lean) checks that closure for any fixed slope and net seam transfer is exactly zero balance and the corresponding vertex moment equation.
- [Matching.lean](Matching.lean) checks the binary correspondence with perfect three-dimensional matching on a three-layer graph. All local cycles have length two, and only the incoming arm of each triple has gain two. It also checks an instance that closes on the half grid but not with binary repairs.
- [Precision.lean](Precision.lean) checks a different graph with `k` relays. Grid `1/d` admits repairs exactly when `2^(k+1) - 1` divides the positive integer `d`. Every solution has slope zero, and the arc amounts are forced.

The paper also derives the unit-gain flow algorithm, the strong NP-completeness corollary, and a general precision upper bound. Those arguments are not Lean theorems.

To check the new results, run `lake build LeanProofs.Research.CoupledCycleCalibration.Matching LeanProofs.Research.CoupledCycleCalibration.Precision` from the repository root.

## Exact closure without repairs

Two cycles have integer residuals `r` and `s`, lengths `n` and `m`, and positions `x` and `y`. The positions start at zero and share the initial slope `v`. At each index before its cycle length, the second difference equals the corresponding residual. Closure requires both the position and the next position to return to their initial values.

1. Define the partial residual sum `S(k) = sum_{i<k} r(i)` and the weighted moment `M(k) = sum_{i<k} i * r(i)`. The Lean definitions `sum` and `moment` use these recurrences over integers.
2. Starting with slope `v`, construct `path r v` by adding `v + S(k)` at step `k`. Its second difference at `k` is `r(k)`. Conversely, the recurrence determines every position through index `n + 1` for any path satisfying the residual equations through index `n - 1`.
3. The slope after `k` steps is `v + S(k)`. The position is `k * v + (k - 1) * S(k) - M(k)`. These identities also hold at `k = 0`, with the subtraction interpreted in the integers.
4. Closure of the slope forces `S(n) = 0`. Closure of the position then forces `n * v = M(n)`. Conversely, both equations make the constructed path close. The theorem `fits_iff` proves this equivalence for each fixed integer slope.
5. Apply the single-cycle result twice with the same `v`. The theorem `coupled_solvability` proves simultaneous solvability exactly when both residual sums vanish and one integer `v` satisfies `n * v = M(n)` and `m * v = M(m)`. The two cycle lengths may be any natural numbers, including zero, so the theorem covers the requested positive-length case.
6. When `n > 0`, `coupled_divisibility_criterion` eliminates the shared slope. It requires `n` to divide `M(n)` and `m * M(n) = n * M(m)`, in addition to the two zero-sum conditions. The cross-product equality makes the slope obtained by division work for the second cycle. No positivity assumption on `m` is needed.

For example, take `n = 2` and residuals `[2, -2]`. Their sum is zero, their moment is `-2`, and closure requires `v = -1`. Take `m = 3` and residuals `[3, 0, -3]`. Their sum is also zero, their moment is `-6`, and closure requires `v = -2`. Each cycle closes by itself, but they cannot share a slope. The cross products are `3 * (-2) = -6` and `2 * (-6) = -12`, so the coupled criterion detects the obstruction.

## Bounded repairs

7. For a cycle of length at least two, allow subtraction of `t` from the first residual and addition of `t` to the second. This keeps the sum fixed and adds `t` to the moment. Each cycle has its own permitted range `[-decrease, increase]`, where both limits are nonnegative amounts, so doing nothing is allowed.
8. To close at slope `v`, the repair must make the moment equal to the length times `v`. This specifies the repair completely. The cycle's limits now give a lower and upper bound on `v`; round the lower bound up and the upper bound down, because the slope is an integer.
9. All cycles can be repaired together exactly when each has zero residual sum and no rounded lower endpoint exceeds any rounded upper endpoint. `joint_repair_iff` proves this criterion. For a nonempty list of balanced cycles satisfying the endpoint conditions, the largest lower endpoint is the least feasible slope. `least_calibration` proves the interval part of that claim.
10. In the example above, let the first cycle transfer `t = -2` and keep the second unchanged. The first moment moves from `-2` to `-4`; both cycles now close at slope `-2`. A first-cycle repair range of `[-1, 0]` would not suffice.
