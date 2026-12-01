# Where the walls are for skip-step ramps

[Illustrated paper (PDF)](paper/skip-step-ramp.pdf) · [LaTeX source](paper/skip-step-ramp.tex)

A ramp starts and ends at zero, stays nonnegative, and obeys both step limits below. With a ceiling `H` and a fixed positive weight `q` per jump of size two, `strip_spectrum_iff` reduces the nonzero spectrum to a two-by-two determinant, regardless of `H`. Lean also checks the bulk plane-wave condition and the two equations that fix the shift at the floor. [Lean spectral proof](StripSpectrum.lean)

The paper computes the effective width `H + 2δ(q)` and the finite-strip prefactor. It proves a diffusive-scale Brownian excursion maximum law and a relative-error estimate below that scale which matches the finite-strip Perron term. These analytic results are not checked by Lean.

`weighted_ramp_count` and `weighted_ramp_count_with_ceiling` retain the exact enumeration for arbitrary natural landing and jump weights. At length four there are 14 ramps. With jump weight two their total weight is 40, or eight under ceiling one. [Lean enumeration and checked examples](Enumeration.lean)

## The original height envelope

1. Assign a natural-number height to each index from zero through `n`. Both endpoints have height zero. Adjacent heights differ by at most two, and heights two indices apart differ by at most one.
2. To bound the height from the left, count one unit for each pair of steps away from zero. If the distance is odd, count two more units for the leftover step. Call that bound `cost d` at distance `d`.
3. Apply the same argument from the right endpoint. Every admissible height at index `i` is at most `min (cost i) (cost (n - i))`. The theorem `pointwise_bound` proves this for `i ≤ n`.
4. Build a ramp by taking the smaller of the two bounds at every index. Both bounds obey the same step limits, and taking the smaller value keeps those limits. This ramp is zero at both ends and attains the maximum height at every index at once.
5. For `n = 4`, the envelope has heights `0, 2, 1, 2, 0`. It meets both limits and no admissible ramp is higher at any of those indices.

[Lean proof: `simultaneous_maximum`](Proof.lean)
