# Sparse quadratic checksum

[Illustrated paper (PDF)](paper/bounded-span.pdf) · [LaTeX source](paper/bounded-span.tex) · [Span proof](Span.lean)

## How short can an undetected correction be?

Three signed integer edits have to preserve the sum and first moment exactly, and the quadratic moment modulo `m`. We bound the absolute value of each edit by a cap `B` and minimize the distance between the two outer sites. A window with a smaller span catches every nonzero correction of this kind.

For squarefree `m` with smallest prime factor `p`, the minimum is `2m` at caps from `2` through `p-1`. At cap `p` it drops to `m`. If `m` is odd and has a second prime factor `q`, the next drop is at the smaller of `q` and `2p`. It is `m/p` in the first case and `2m/p` in the second. The modulus `35` has minimum spans `70`, `35`, and `7` at caps `4`, `5`, and `7`.

At cap two and odd `m`, a feasible span is exactly twice a positive gap whose square is divisible by `m`. The paper shows that two families of yes/no queries suffice for factoring, and that factoring answers both. One fixes the cap at two. The other fixes the span limit at `m`. Lean checks the span laws and factor extraction, not the oracle complexity argument.

```sh
lake build +LeanProofs.Research.SparseQuadraticChecksum.Span
```

## Original fixed-gap theorem

The theorem classifies integer corrections at positions `0`, `p`, and `p + q`. It assumes a Bezout identity `u*p + v*q = 1`, which expresses coprimality. The intended gaps and modulus are positive. The Lean theorem is stronger: it does not require positivity, and it also covers zero and negative moduli under integer divisibility.

1. The plain sum is `x + y + z`. The linear moment is `p*y + (p + q)*z`. If both vanish, eliminating `y` gives `p*x = q*z`.
2. Define `t = u*z + v*x`. Multiply the Bezout identity by `x` and use `p*x = q*z`. This gives `x = q*t`. The same identity gives `z = p*t`. The plain sum then gives `y = -(p + q)*t`. The theorem `primitive_line` checks these identities.
3. Substitute this line into the quadratic moment. Its value is `p*q*(p + q)*t`, as checked by `quadratic_identity`.
4. Therefore `invisible_iff` says exactly that an invisible triple has the form `(q*t, -(p + q)*t, p*t)` and that `m` divides `p*q*(p + q)*t`. Conversely, every such triple satisfies both exact moments and the modular quadratic condition.
5. The theorem `factorized_obstruction` makes cancellation explicit. If the modulus is `d*k`, the coefficient is `d*c`, `d` is nonzero, and `a*c + b*k = 1`, then `d*k` divides `d*c*t` exactly when `k` divides `t`. The factorization and the second Bezout witness are inputs, so no gcd library is needed.
6. For a prime-power example, take `p = q = 1` and modulus `2^(n+1)`, written in Lean as `2 * 2^n`. The triple is `(t, -2*t, t)`. The theorem `power_of_two_obstruction` proves that it is invisible exactly when `2^n` divides `t`, for every natural `n`. For example, modulus 8 requires `t` to be divisible by 4. The correction `(4, -8, 4)` is invisible, while `(1, -2, 1)` is not.

Check the proof with `lake env lean LeanProofs/Research/SparseQuadraticChecksum/Proof.lean`.
