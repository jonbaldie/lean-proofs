# Checkpoints for the unrestricted threshold

The [paper](paper/reflection-threshold.pdf) classifies reflection-symmetric supports. None of the arguments below assumes reflection. They do not decide whether an asymmetric support of size `r + 2` exists for an order `r ≥ 5`. They are written proofs and reductions, not Lean declarations.

## Which results are already available

| Prior work | What it supplies | What it does not settle here |
| --- | --- | --- |
| [Mattarei, Lemma 1 and Theorem 3](https://arxiv.org/abs/math/0512239) | The characteristic-zero term bound and the fixed-degree, minimal-term characterization. | The cap on weights, or the next support size. |
| [Borwein, Erdélyi and Kós, §§1–2](https://doi.org/10.4064/aa159-4-7) | Multiplicity bounds for polynomials of bounded degree with a constraint comparing the constant term and a coefficient norm. | The support-size problem for unrestricted degree and integral coefficients of magnitude at most two. |
| [Coppersmith, Mossinghoff, Scheinerman and VanderKam, §§1–2](https://arxiv.org/abs/2304.11254) | The multiset formulation, symmetric ideal identities, and arithmetic obstructions on ideal-solution constants. | The union-support threshold under a cap on net multiplicities. A multiset symmetry hypothesis is stronger than symmetry of the union. |
| [Hobby and Rice](https://doi.org/10.1090/S0002-9939-1965-0178292-5) | The general sign-balancing setting for the cumulative moment test. | The integral weight cap and the folded-square restriction. The paper derives the explicit Chebyshev nodes. |
| [González-Jiménez and Xarles, Prop. 3](https://doi.org/10.1112/S1461157013000259) ([Prop. 5 in the preprint](https://arxiv.org/abs/1301.5122)) | Explicitly excludes four squares at indices `{0,1,3,4}` of a nonconstant arithmetic progression. Clear square-root denominators for the rational version. | Why a reflected moment configuration must fold to this pattern at order six. |
| [Buhler, Golan, Pratt and Wagon, §4](https://arxiv.org/abs/1912.03491) | Boyd’s roots-of-unity method and the residue-imbalance congruences of Berend–Golan (see the attribution introducing Prop. 4.3). | The combination with near-minimal sparsity and the cap-two cumulative shapes. |

The [six-site result](FourMoments.lean) remains intact. Its construction is a classical three-square progression. The novelty claim here is limited to the all-orders reflection argument relative to the sources above. The argument for the smallest possible support, the PTE polynomial encoding, and the elliptic curve are classical components, not separate priority claims.

## The possible cumulative weights

Order the sites and form the `r + 1` cumulative levels between successive sites. The levels have at least `r − 1` sign changes after ignoring zeros. The proof is the sign test from the paper: integrating the cumulative step function against a monomial of degree at most `r − 2` gives zero by telescoping. A polynomial with one root per sign change, with suitable overall sign, would contradict this if there were fewer than `r − 1` changes. Include outside levels zero when taking jumps; each jump is nonzero and has magnitude at most two.

This leaves exactly the following *candidate shapes* for the cumulative levels. The shape alone does not imply moment vanishing.

| Shape | Forced levels | Entries per PTE side | Odd weights |
| --- | --- | ---: | ---: |
| No zero; every pair of consecutive levels has opposite signs | All levels have magnitude one. | `r + 1` | 2 |
| No zero; one adjacent same-sign pair | The pair is at a boundary, with outer level of magnitude two. All other levels have magnitude one. | `r + 1` | 2 |
| One zero; all nonzero levels alternate after deleting it | The zero is interior. Only a boundary level immediately next to that zero can have magnitude two; all others have magnitude one. | `r` if all nonzero levels have magnitude one, otherwise `r + 1` | 4 in the former case, 2 in the latter |

Here is why there are no other shapes. There cannot be two zeros: the remaining levels would permit at most `r − 2` sign changes. Opposite adjacent levels must both have magnitude one by the jump cap. In the same-sign case an internal repeated-sign pair would have an opposite neighbor on each side, forcing equal levels in the pair, which would give a zero jump. In the one-zero case only an outside neighbor of the zero can lack an opposite adjacent level. The total absolute weight is the total variation of the levels including the outside zeros. For alternation after deleting zeros it is twice the sum of the level magnitudes. For the boundary repetition it is unchanged from the fully alternating case: the outside jump increases by one and the jump inside the repeated-sign pair decreases by one. Halving the variation gives the size of either PTE side. Counting the jumps of magnitude one gives the last column.

Let `P+` and `P−` be the monic polynomials whose roots are the expanded multisets on each side. Newton's identities give `deg(P+ − P−) ≤ m − r` for a side size `m`. The difference is nonzero since the two multisets are nonempty and disjoint. Thus every candidate of size `r + 2` with `r ≥ 4` has one of these two algebraic forms:

- **Four odd weights.** The two side polynomials have degree `r` and differ by a nonzero constant. Their combined simple roots are exactly the four odd-weight sites.
- **Two odd weights.** The two side polynomials have degree `r + 1` and differ by a nonconstant affine polynomial. The difference cannot be constant, since that would give the next moment by Newton's identities, contradicting the rational minimal-support bound in the paper. Their remaining roots are double. If `r` is odd then the two simple roots belong to the same side; if `r` is even then each side has one simple root. This follows by taking each side degree modulo two.

The two-odd-weight case leads to a quadratic polynomial Pell equation. For odd `r`, one side is a square and the other is `(T-a)(T-b)` times a square, with `a,b` the two simple roots. For even `r`, the side polynomials have one simple factor each; multiply the difference by either simple factor to reach the same quadratic radicand. The remaining task in this case is to decide when both sides split over the rationals with the required real root order. The four-odd-weight case needs a separate argument.

## Arithmetic checks for any proposed set of sites

After clearing site denominators, work in integer coordinates. For sites `x_i` put `D_i = ∏_{j ≠ i}(x_i − x_j)`. For `r + 2` sites the exact condition is that there are integers `A,B` with

```
c_i D_i = A + B x_i   for every i,   c_i ∈ {−2,−1,1,2}.
```

Indeed, the vectors with coordinates `1/D_i` and `x_i/D_i` belong to the moment kernel by comparing leading coefficients in Lagrange interpolation. They are independent. The first `r` rows of the Vandermonde matrix are independent since a nonzero polynomial of degree less than `r` cannot vanish at all the sites. This gives the kernel description over the rationals. For integer sites and weights, `B = M_r` and `A = M_{r+1} − B ∑ x_i` are integers. For the second formula, the degree `r + 2` monomial modulo `∏(T−x_i)` has leading coefficient `∑ x_i` in degree `r + 1`. Hence two sites and their proposed weights determine the candidate line; testing its values at the other sites is an exact fixed-support test, not a bound on the gaps.

There is also a restriction on the weights in each residue class. This uses the classical root-of-unity method, not a priority claim for the sieve. Translate the sites so `F(z) = ∑ c_x z^x` is an integer polynomial divisible by `(z−1)^r`. Let `S = ∑ |c_x| ≤ 2r + 2`. For a prime power `q = p^a`, if

```
p^r > S^φ(q),
```

then the total weight of every class modulo `q` is zero as an integer. To prove it, let `ζ` be a primitive `q`th root. If `F(ζ)` is nonzero, the norm of `F(ζ)` is a nonzero integer divisible by `p^r` since the absolute norm of `1−ζ` is `p`. But its absolute value is at most `S^φ(q)` by applying the triangle inequality to each conjugate. So `F(ζ) = 0`. The same inequality holds for the smaller `p`-power conductors. For each conductor, reduce `F` modulo `z^q−1` to obtain its polynomial of class weights. Divisibility by `Φ_q(z) = 1+z^(q/p)+⋯+z^((p−1)q/p)` makes the class weights above any fixed class modulo `q/p` equal, since the quotient has degree less than `q/p`. Induct from the total weight zero at conductor one to conclude that each equal class weight is zero.

In particular at order five, both modulus two and modulus three pass the inequality even at the upper bound `S = 12`. Every occupied class for each modulus must contain both signs. The conditions apply separately and do not imply class balancing modulo six.

## The first unresolved order

A seven-site order-five solution must be asymmetric. The exact fixed-support test, the two multiset polynomial forms, and the two residue tests apply at every span. They do not currently bound the span or exclude all seven-site solutions.

The polynomial of the six-site witness times `1−z^4` gives eight sites:

```
(0,−1), (1,2), (3,−1), (5,−2), (6,2), (8,1), (10,−2), (11,1)
```

Its moments of degrees zero through five are `0, 0, 0, 0, 0, 2880`. Thus the unrestricted minimum at order five is either seven or eight. A bounded search without a proved span bound cannot settle the choice.
