# A maximum ramp with two step limits

1. Assign a natural-number height to each index from zero through `n`. Both endpoints have height zero. Adjacent heights differ by at most two, and heights two indices apart differ by at most one.
2. To bound the height from the left, count one unit for each pair of steps away from zero. If the distance is odd, count two more units for the leftover step. Call that bound `cost d` at distance `d`.
3. Apply the same argument from the right endpoint. Every admissible height at index `i` is at most `min (cost i) (cost (n - i))`. The theorem `pointwise_bound` proves this for `i ≤ n`.
4. Build a ramp by taking the smaller of the two bounds at every index. Both bounds obey the same step limits, and taking the smaller value keeps those limits. This ramp is zero at both ends and attains the maximum height at every index at once.
5. For `n = 4`, the envelope has heights `0, 2, 1, 2, 0`. It meets both limits and no admissible ramp is higher at any of those indices.

[Lean proof: `simultaneous_maximum`](Proof.lean)
