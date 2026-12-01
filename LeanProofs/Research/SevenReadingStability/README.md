# Seven-reading stability

[Shared research paper (PDF)](paper/integer-stencil-windows.pdf) · [LaTeX source](paper/integer-stencil-windows.tex) · [Joint Lean proof](JointCriterion.lean)

## Independent endpoint distances

`physical_joint_feasible_iff` handles any integer `A ≥ 3` and any positive left and right distances `L` and `R`, whether equal or unequal. Each signed side has a largest attainable first reading, computed by a terminal recurrence and a floor. Feasibility requires `0 ≤ M ≤ D` and the two capacities to sum to at least `A*M − D`. The same theorem covers the [coefficient-three PeakStencil result](../../Results/PeakStencil/README.md).

Run `lake build LeanProofs.Research.SevenReadingStability.JointCriterion` from the repository root to check the joint result and both specializations.

## Equal distances: exact integer feasibility

Fix an integer `A ≥ 3`, a peak `M ≥ 0`, an output budget `D ≥ 0`, and a positive radius `n`. Theorem `feasible_iff_terminal` decides whether such an integer window exists. Start with `u₀ = M` and `u₁ = ceil((A M − D)/2)`, then use `uⱼ₊₂ = A uⱼ₊₁ + uⱼ − D`. The window is feasible exactly when `uₙ ≤ M`. The Lean statement writes the radius as `n + 1` to make it positive by construction.

Theorem `feasible_iff_parity` gives the equivalent continuant test. At radius three, `seven_feasible_iff` restates it using the original `Readings`, `peak`, and `outputsBounded`:

`(A³ + 3A − 2) M + (A² + 1) ((A M − D) mod 2) ≤ (A² + 2A + 3) D`.

At `A = 3` and `M = 1`, the continuous threshold rounds up to `2`, but the exact integer minimum is `3`. The theorem `seven_rounding_gap` checks the integer boundary. For any radius, `half_grid_iff` checks feasibility on the half-integer grid by doubling the data, and `integer_at_next_budget` proves that one extra budget unit always suffices.

Run `lake build LeanProofs.Research.SevenReadingStability.IntegerCriterion` from the repository root to check the integer result and its dependency on the original proof.

## Original sharp bound

For an integer filter parameter `A ≥ 3`, take seven integer samples from `x₋₃` through `x₃`. Each sample has absolute value at most `M`, and the center has absolute value exactly `M`. Each of the five internal outputs `A*xᵢ + xᵢ₋₁ - xᵢ₊₁` has absolute value at most `D`. The theorem `stability` proves

`(A³ + 3A - 2) M ≤ (A² + 2A + 3) D`.

The definition `bounded b x` expresses an absolute bound as `-b ≤ x ∧ x ≤ b`. It applies uniformly to the samples and outputs, without introducing division.

1. First suppose the center equals `M`. Write `u = x₁ - x₋₁` and `v = x₂ + x₋₂`. The upper bound on the center output gives `A M - u ≤ D`.
2. Add the upper bound for the output at `1` to the negated lower bound for the output at `-1`. This gives `A u + 2M - v ≤ 2D`.
3. Add the upper bound at `2` to the negated lower bound at `-2`. The two edge samples have absolute value at most `M`, so `A v + u - 2M ≤ 2D`.
4. Multiply these three inequalities by `A² + 1`, `A`, and `1`, respectively. The multipliers are nonnegative. Adding the results cancels `u` and `v` and gives the stated inequality. The theorem `elimination` checks this algebra independently.
5. If the center equals `-M`, negate every sample. The sample and output bounds survive the sign change, and the center becomes `M`. The theorem `stability` covers both cases.
6. The bound is attained for every integer `A ≥ 3`. Set `M = A² + 2A + 3` and `D = A³ + 3A - 2`. Set the nonnegative-index samples to `M`, `A² + 1`, `A² + 5`, and `M`, and set `x₋ᵢ = (-1)ⁱ xᵢ`. The theorem `witness_sharp` checks the peak, all five output bounds, the center, and equality. Thus the displayed coefficients cannot give a strictly stronger ratio under the same hypotheses.
7. For example, `A = 3` gives the samples `(-18, 14, -10, 18, 10, 14, 18)`. The five outputs are `(34, -34, 34, 34, 34)`. Hence `M = 18`, `D = 34`, and both sides of the inequality equal `612`. The theorem `example_three` checks this instance.

Run `lake env lean LeanProofs/Research/SevenReadingStability/Proof.lean` from the repository root to check the proofs.
