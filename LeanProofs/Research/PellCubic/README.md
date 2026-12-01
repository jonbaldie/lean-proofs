# The cubic moment gap near square triangular numbers

[Illustrated research paper (PDF)](paper/pell-cubic.pdf) · [LaTeX source](paper/pell-cubic.tex)

Pick two sets of integers from the same row. They must have the same number of entries, the same total, and the same sum of squares. How different can their sums of cubes be? Allowing fractional choices makes the problem easier. This result measures exactly what is lost by requiring whole choices in the families below.

Choose an integer weight $u_x$ from $\{-1,0,1\}$ at each site $x=-m,\ldots,m$. Impose $\sum_x u_x=\sum_x x u_x=\sum_x x^2u_x=0$. How large can $\sum_x x^3u_x$ be? Equivalently, choose two disjoint subsets of the grid with equal cardinality, sum, and sum of squares. Maximize the difference of their sums of cubes.

Let $1\le r\le m$, $d=m(m+1)/2-r^2$, and $h=|d|>0$. Assume $r>144h^2$. Write

$$
q(x)=x(x^2-r^2),\qquad s_x=\operatorname{sgn} q(x),\qquad
B=\sum_{x=-m}^m |q(x)|.
$$

The maximum with real weights in $[-1,1]$ is $B$. The formal identity `envelope_closed` gives $B=r^4-r^2+2d(r^2+d)$. The integer maximum is $B-G$, and exactly one grid word attains it.

| Defect | Gap $G$ | Changes to the sign word $s$ |
|---|---|---|
| $d=-h$ | $2h(r^2-h^2)$ | Set the weights at $-h$ and $h$ to zero. |
| $d=h$ | $2h(r-h)(2r-h)$ | Set the weights at $\pm(r-h)$ to zero. Set $u_{-r}=1$ and $u_r=-1$. |

For fixed $h$, the gap has leading term $2hr^2$ on the negative branch and $4hr^2$ on the positive branch. The maximization ranges over all feasible words, including asymmetric ones. The constant 144 is a sufficient threshold. Its optimal value is open here.

The main declaration is `PellCubic.exact_integrality_gap`. It proves attainment and the upper bound for weights in any linearly ordered field, the exact difference of the two optima, and uniqueness of the integer word on the grid. `cubic_extremum` gives the integer statement on its own. The input equation uses twice the defect to avoid division. [Proof.lean](Proof.lean)

## Numbered walkthrough

1. **Compute the relaxation and construct the integer words.** On any feasible word, the cubic objective equals $\sum q(x)u_x$, since the linear moment vanishes. Termwise maximization bounds this by $B$. The sign word has zeroth and second moments zero and first moment $2d$. The two roots $\pm r$ allow a correction at zero cost. Set $u_r=-d/r$ and $u_{-r}=d/r$ in the relaxed word. For the two integer words in the table, direct moment identities prove feasibility and evaluate the loss. [Grid.lean](Grid.lean) · [Relaxation.lean](Relaxation.lean)

2. **Localize a competitor that matches or beats the proposed value.** Split each difference $u_x-s_x$ into signed unit edits $(x,e)$, including two edits when the weight changes by two. Every edit costs $-e q(x)\ge0$. Write $x=ar+b$ using the nearest root $ar$, where $a\in\{-1,0,1\}$. Factoring the cubic gives $4|q(x)|\ge3r^2|b|$ in all three regions. The candidate costs at most $4hr^2$, so the total edit distance is at most $6h$, and the sum of squared distances is at most $36h^2$. All edit sums in the following steps count multiplicity. [Encoding.lean](Encoding.lean) · [Local.lean](Local.lean)

3. **Separate the moment equations by powers of $r$.** The first-moment correction gives $r\sum ae+\sum be=-2d$. The second gives $r^2\sum a^2e+2r\sum abe+\sum b^2e=0$. The distance estimates force the lowest-order remainder in each equation to have magnitude below $r$. A multiple of $r$ in that interval must vanish. Dividing the second equation by $r$ and applying the same argument yields $\sum ae=\sum a^2e=\sum abe=\sum b^2e=0$ and $\sum be=-2d$. [Local.lean](Local.lean)

4. **Determine which region can carry the correction.** Let $C$ be the total edit distance in the central region and $U$ the total in the outer regions. The direction of every nonroot edit gives $C-U=-2d$. The leading cubic loss is $r^2(C+2U)$. With $K=6h$, its downward error is bounded by $(3r+K)K^2<r^2$. When $d<0$, every positive $U$ would exceed the candidate loss. When $d>0$, the same argument excludes positive $C$. This is where integrality rules out a competitor that mixes the two regions. [Bands.lean](Bands.lean) · [Threshold.lean](Threshold.lean)

5. **Concentrate the surviving edits.** For negative $d$, the two sides of the centre have equal sums of squared distances. Their total distance is $2h$, so the smaller side has distance at most $h$, and the common square sum is at most $h^2$. Every distance $t$ therefore satisfies $t^3\le h^2t$. Equality in the total cubic saving forces every nonzero distance to be $h$. For positive $d$, the mixed moment $\sum abe=0$ assigns distance $h$ to each outer region. An inward edit saves $f(t)=3rt^2-t^3$ from its leading cost. Two positive distances $u,v$ with $u+v\le h$ satisfy $f(u+v)-f(u)-f(v)=3uv(2r-u-v)>0$. Each side must concentrate at one inward site to attain equality. [Loss.lean](Loss.lean) · [Exact.lean](Exact.lean)

6. **Recover the unique word.** At equality, every change lies in $\{0,\pm r,\pm k\}$, with $k=h$ or $k=r-h$ according to the sign of $d$. Two maximizing words agree away from these sites. On the five sites, their differences have zero moments against $1,x,x^2,a,a^2$. The proof solves these five equations in the central and outer cases and gets zero at each site. [Support.lean](Support.lean) · [Uniqueness.lean](Uniqueness.lean)

7. **Pass to unbounded families.** The equation $(2m+1)^2-8r^2=1+8d$ is preserved by $(m,r)\mapsto(3m+4r+1,2m+3r+1)$. The new radius is strictly larger. From any seed with $r\le m$ and nonzero defect, `unbounded_cubic_extrema` produces a grid above any requested radius with that defect and the stated unique maximum. The seeds $(2,2)$ and $(4,3)$ give $d=-1$ and $d=1$. For example, the theorem gives gaps $278{,}256$ at $(527,373)$ and $1{,}494{,}506$ at $(865,612)$. [Families.lean](Families.lean) · [Proof.lean](Proof.lean)

## Related work

Borwein and Mossinghoff study polynomials with coefficients in $\{-1,0,1\}$ and prescribed vanishing at 1. Their extremal parameter is the smallest degree that permits the prescribed vanishing. For the present word, put $P(z)=\sum_x u_x z^{x+m}$. The three moment constraints give divisibility by $(z-1)^3$, and $P'''(1)=\sum_x x^3u_x$ on feasible words. Thus the coefficient class and vanishing condition have a direct precedent. The objective here is the largest third derivative under a fixed degree bound. [P. Borwein and M. J. Mossinghoff, *Polynomials with Height 1 and Prescribed Vanishing at 1*, Experimental Mathematics 9 (2000), 425–433](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf)

Domich, Lawrence, and Shier give a finite-grid precedent for the relaxation. Section 2 formulates discrete polynomial least-absolute-deviation fitting. Their equations (3) and (4) use equal power sums on positive and negative residual sites as an optimality condition. In the present problem, fitting $x^3$ by the linear polynomial $r^2x$ gives the residual $q$. The adjustable weights at its three zeros supply a certificate of the relaxed optimum. The arithmetic question begins when those weights must also be ternary. [P. Domich, J. Lawrence, and D. Shier, *Generators for Discrete Polynomial L₁ Approximation Problems*, Journal of Research of the National Bureau of Standards 84 (1979), §2](https://nvlpubs.nist.gov/nistpubs/jres/84/jresv84n6p455_A1b.pdf)

Yuditskii describes the duality between an extremal $L^1$ problem and Markov's bounded-density moment problem in a continuous setting. It gives further context for the sign profile in the relaxation. [Roth, Siegel, and Vardy](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/spect.pdf) study the first surviving moment for binary spectral-null words, including related switching locations. Their binary constraint differs from the ternary constraint here.

If odd symmetry is imposed, the integer optimization reduces to a partition with at most two copies of each part. Taking the largest parts first gives the stated optimizer by [strict convex majorization](https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/inequalities-for-certain-classes-of-convex-functions/1AC980A9323BCB6503A1AF6E1B6F47A9). That argument does not apply to arbitrary feasible ternary words: averaging a word with its signed reflection can create half-integer coefficients. The contribution examined here is uniqueness and the exact gap **without an assumed symmetry**, throughout the sufficient window $r>144h^2$. These comparisons leave publication priority open. [P. Yuditskii, *On the L¹ extremal problem for entire functions*, Journal of Approximation Theory 179 (2014), 63–93](https://doi.org/10.1016/j.jat.2013.11.011)

## Verification

The module uses Lean 4.36.0 with its standard library. The root library imports the complete theorem. Run the following from the project root.

```sh
lake build
lake env lean --stdin <<'LEAN'
import LeanProofs
#print axioms PellCubic.cubic_extremum
#print axioms PellCubic.exact_integrality_gap
#print axioms PellCubic.unbounded_cubic_extrema
LEAN
```

Each declaration reports `propext`, `Classical.choice`, and `Quot.sound`.
