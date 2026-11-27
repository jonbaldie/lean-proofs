# Sparse quadratic checksum

The theorem classifies integer corrections at positions `0`, `p`, and `p + q`. It assumes a Bezout identity `u*p + v*q = 1`, which expresses coprimality. The intended gaps and modulus are positive. The Lean theorem is stronger: it does not require positivity, and it also covers zero and negative moduli under integer divisibility.

1. The plain sum is `x + y + z`. The linear moment is `p*y + (p + q)*z`. If both vanish, eliminating `y` gives `p*x = q*z`.
2. Define `t = u*z + v*x`. Multiply the Bezout identity by `x` and use `p*x = q*z`. This gives `x = q*t`. The same identity gives `z = p*t`. The plain sum then gives `y = -(p + q)*t`. The theorem `primitive_line` checks these identities.
3. Substitute this line into the quadratic moment. Its value is `p*q*(p + q)*t`, as checked by `quadratic_identity`.
4. Therefore `invisible_iff` says exactly that an invisible triple has the form `(q*t, -(p + q)*t, p*t)` and that `m` divides `p*q*(p + q)*t`. Conversely, every such triple satisfies both exact moments and the modular quadratic condition.
5. The theorem `factorized_obstruction` makes cancellation explicit. If the modulus is `d*k`, the coefficient is `d*c`, `d` is nonzero, and `a*c + b*k = 1`, then `d*k` divides `d*c*t` exactly when `k` divides `t`. The factorization and the second Bezout witness are inputs, so no gcd library is needed.
6. For a prime-power example, take `p = q = 1` and modulus `2^(n+1)`, written in Lean as `2 * 2^n`. The triple is `(t, -2*t, t)`. The theorem `power_of_two_obstruction` proves that it is invisible exactly when `2^n` divides `t`, for every natural `n`. For example, modulus 8 requires `t` to be divisible by 4. The correction `(4, -8, 4)` is invisible, while `(1, -2, 1)` is not.

Check the proof with `lake env lean LeanProofs/Research/SparseQuadraticChecksum/Proof.lean`.
