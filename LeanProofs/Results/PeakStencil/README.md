# A bound for a peak in a three-point stencil

[Shared research paper (PDF)](../../Research/SevenReadingStability/paper/integer-stencil-windows.pdf) · [LaTeX source](../../Research/SevenReadingStability/paper/integer-stencil-windows.tex) · [Joint Lean proof](../../Research/SevenReadingStability/JointCriterion.lean)

1. Take five integer readings `a, b, c, d, e`. At each interior position, calculate three times the center reading plus the left reading minus the right reading. Call the three outputs `3*b+a-c`, `3*c+b-d`, and `3*d+c-e`.
2. Suppose every reading is between `-m` and `m`, the center `c` is either `m` or `-m`, and every output is between `-D` and `D`. Then `peak_bound` proves `9*m ≤ 5*D`. The hypotheses make `m` the absolute value of the center and make the center an absolute peak.
3. First take `c = m`. The lower bound on the first output and `a ≤ m` imply `3*b ≥ -D`. The upper bound on the third output and `e ≤ m` imply `3*d ≤ D`.
4. Multiply the upper bound `3*m+b-d ≤ D` for the middle output by three. Substitute the bounds on `3*b` and `3*d` to get `9*m ≤ 5*D`.
5. If `c = -m`, reverse the signs in the same argument. The theorem proves both cases with integer linear arithmetic.
6. The readings `5, -3, 5, 3, 5` give outputs `-9, 9, 9`. With `m = 5` and `D = 9`, both sides of the bound equal `45`. This shows that the factor `5/9` in the bound on `m` cannot be made smaller.

[Lean proofs: `peak_bound` and `sharp_witness`](Proof.lean)

## Exact integer feasibility for longer windows

Passing `9*m ≤ 5*D` does not ensure that an integer window exists. For example, `m = 1` and `D = 2` satisfy the inequality but admit no five-reading integer solution.

For any positive distances to the endpoints, `physical_feasible_iff` in [Window.lean](Window.lean) gives the exact test at `A = 3`. A recurrence and one floor division per side compute the largest attainable signed first readings. Their sum must be at least `3*m − D`, with `0 ≤ m ≤ D`. At equal distances, `symmetric_parity_iff` gives the parity correction. `physical_one_unit_rounding` proves that raising the budget by one suffices when a scaled integer witness exists (equivalently, when a rational witness exists). The five-reading example shows that one extra unit can be necessary.

This is the coefficient-three specialization of the [joint criterion](../../Research/SevenReadingStability/README.md), which also allows any integer `A ≥ 3`. Run `lake build LeanProofs.Results.PeakStencil.Window` to check the specialization or `python3 LeanProofs/Results/PeakStencil/reproduce.py` to reproduce the small-instance checks.
