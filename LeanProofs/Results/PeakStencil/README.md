# A bound for a peak in a three-point stencil

1. Take five integer readings `a, b, c, d, e`. At each interior position, calculate three times the center reading plus the left reading minus the right reading. Call the three outputs `3*b+a-c`, `3*c+b-d`, and `3*d+c-e`.
2. Suppose every reading is between `-m` and `m`, the center `c` is either `m` or `-m`, and every output is between `-D` and `D`. Then `peak_bound` proves `9*m ≤ 5*D`. The hypotheses make `m` the absolute value of the center and make the center an absolute peak.
3. First take `c = m`. The lower bound on the first output and `a ≤ m` imply `3*b ≥ -D`. The upper bound on the third output and `e ≤ m` imply `3*d ≤ D`.
4. Multiply the upper bound `3*m+b-d ≤ D` for the middle output by three. Substitute the bounds on `3*b` and `3*d` to get `9*m ≤ 5*D`.
5. If `c = -m`, reverse the signs in the same argument. The theorem proves both cases with integer linear arithmetic.
6. The readings `5, -3, 5, 3, 5` give outputs `-9, 9, 9`. With `m = 5` and `D = 9`, both sides of the bound equal `45`. This shows that the factor `5/9` in the bound on `m` cannot be made smaller.

[Lean proofs: `peak_bound` and `sharp_witness`](Proof.lean)
