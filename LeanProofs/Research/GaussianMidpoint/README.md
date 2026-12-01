# A full-support discrete Gaussian can lose log-concavity after three summands

[Illustrated paper (PDF)](paper/gaussian-midpoint.pdf) · [LaTeX source](paper/gaussian-midpoint.tex)

1. **What fails.** For every dimension $d\ge 5$ and every number of summands $m\ge 3$, choose the centered discrete Gaussian below and add $m$ independent copies. If $P$ is the mass of their sum, there are lattice points $u,h,v$ with $2h=u+v$ and
   $$
   P(h)^2 < P(u)P(v).
   $$
   A log-concave extension would give the opposite inequality. The Gaussian parameter depends on $d$ and $m$. The construction leaves open which smaller dimensions admit such a failure. [Finite-sum theorem](Proof.lean), [normalized theorem](Normalization.lean)

2. **Where the points live.** Write $d=5+k$. Use integer coordinates in which the first five entries are either all even or all odd. The remaining $k$ entries can be any integers. This is a copy of the usual integer lattice in dimension $d$. Given ordinary integer coordinates $(a,b,c,d',e)$, send them to $(2a+e,2b+e,2c+e,2d'+e,e)$ and copy the remaining coordinates. Lean checks the inverse by subtracting the fifth entry and dividing by two. It also checks that this change of coordinates preserves addition. [Lattice and basis](Geometry.lean)

3. **Why the input is Gaussian.** Let $S(x)=x_1+\cdots+x_5$ and $Q(x)=\sum_{i=1}^d x_i^2+S(x)^2$. Give $x$ weight $2^{-tQ(x)}$, where $t=2dm+22$. Every lattice point gets positive weight. The quadratic vanishes at the origin and is positive at every other point. Lean checks that the same quadratic on the ambient coordinates agrees with the lattice energy and is convex for every convex combination. In ordinary real notation, the negative log of the normalized weight is $t\log(2)Q(x)+\log Z$, where $Z$ is the sum of the weights. [Energy and positivity](Geometry.lean), [convex extension of the input energy](Quadratic.lean)

4. **Two ways to reach the endpoints.** In the first five coordinates take $u=(2,2,0,0,0)$, $v=(0,0,2,2,2)$, and $h=(1,1,1,1,1)$. Append zeros to all three targets. Each doubled unit vector has energy 8. Use two of them to reach $u$ and the other three to reach $v$. Fill the remaining summand positions with zeros. These ordered decompositions alone contribute $2^{-16t}$ and $2^{-24t}$ to the respective unnormalized masses. Their geometric mean is $2^{-20t}$. [Endpoint witnesses and midpoint identity](Geometry.lean)

5. **What reaching the midpoint costs.** Subtracting $4S(x)$ from the energy gives $\sum_i x_i^2+(S(x)-2)^2-4$. In the even class this is nonnegative. A nonzero entry among the first five already contributes at least four, and if all five vanish the completed square contributes four. In the odd class the first five squares contribute at least five. Any decomposition of $h$ must use an odd-class point to make its first coordinate odd. Also, the $S$-values of its summands add to five. Restoring $4S$ shows that the total centered energy is at least **21**. This lower bound suffices. [Midpoint energy bound](Geometry.lean)

6. **How to count infinitely many decompositions safely.** Take *any* finite collection of distinct ordered decompositions, and let $D$ be the sum of absolute values of all coordinates in one decomposition. In one coordinate the sum of $2^{-|j|}$ on $[-N,N]$ is exactly $3-2\cdot 2^{-N}$. Enclose the collection in a box and multiply the one-coordinate bounds across its $dm$ entries. The sum of $2^{-D}$ over the collection is at most $4^{dm}$. If $E$ is the total quadratic energy of a midpoint decomposition, $E\ge D$ and $E\ge21$. Our choice of $t$ gives
   $$
   tE \;\ge\; D+21(t-1)=D+20t+1+2dm.
   $$
   Thus every midpoint subsum is at most $2^{-(20t+1)}$, since $2^{-2dm}4^{dm}=1$. The square of that upper bound is one quarter of the endpoint witness product. For $d=5,m=3$, the midpoint bound is $2^{-1041}$ and the endpoint witnesses give $2^{-832}$ and $2^{-1248}$. The extra coordinates range over their full integer domains in this bound. [Finite box sum](Mass.lean), [comparison of the three fibers](Proof.lean)

7. **What Lean checks about infinite sums.** The unconditional theorem `midpoint_cut_failure` compares rational lower cuts. A rational number lies in the product cut when two finite subsums have product strictly above it. Every number below a midpoint product lies below an endpoint product, and the square of the midpoint upper bound belongs only to the endpoint cut. The theorem `normalized_counterexample` works in any linearly ordered field with an ordered rational embedding and suprema for inhabited, rationally bounded families of rationals. It derives the positive partition function $Z$, total normalized mass one, positive mass for every input point, and the strict midpoint inequality for the normalized convolution. Multiplying every atom by $1/Z$ multiplies each finite convolution subsum by $Z^{-m}$. A concrete implementation of the real field and its completeness, and a separate proof that the output law sums to one, are outside the formalization. [Bounded-supremum interface](Supremum.lean), [existence and normalization](Normalization.lean)

8. **What happens with two summands.** A separate theorem treats centered weights $b^{-A(x,x)}$ on $\mathbb Z^d$, with $A$ a symmetric integer-valued bilinear form and $b>1$ rational. Each pair summing to $w$ can be moved to the fiber at $z$ by shifting either member by $z-w$. Both moves preserve distinctness within a finite collection. Comparing the resulting weights shows that every upper bound $C$ on the fiber at $z$ gives the bound $C b^{-A(z,w-z)}$ at $w$. On a log scale this is an affine upper support. Lean constructs the region under all these supports for rational positions and rational heights. It proves closure under rational convex combinations, agreement with the convolution at lattice positions through all rational upper bounds, and nonempty sections. A finite bound on the input partition sum ensures every section also has an excluded height. This proves the rational hypograph version of two-fold extensibility. Arbitrary real forms, shifts, and an extension function on all real positions remain outside the checked two-fold result. [Two-fold support and hypograph](TwoFold.lean)

9. **How this relates to the literature.** In the journal version, Fradelizi, Gavalakis, and Rapaport ask about sums of identically distributed log-concave lattice variables in Question 40 and single out multivariate discrete Gaussians. Example 41 proves preservation for a centered isotropic Gaussian in standard integer coordinates. In [arXiv v4](https://arxiv.org/abs/2401.15462v4), they remove the general question after noting that a Reeve tetrahedron already gives a finite-support obstruction. The construction here instead uses an anisotropic Gaussian with positive mass at every lattice point; its relative weights force the failure. Genise, Micciancio, Peikert, and Walter study Gaussian convolution and approximation under smoothing hypotheses in Section 4. The strict inequality above concerns an exact mass comparison. [Fradelizi, Gavalakis, and Rapaport](https://link.springer.com/article/10.1007/s00454-025-00813-7), [Genise, Micciancio, Peikert, and Walter](https://web.eecs.umich.edu/~cpeikert/pubs/gaussians.pdf)

## Recheck

Run `lake build` from the repository root with its pinned Lean 4.36.0 toolchain. To inspect the assumptions of the main results, run the following from the same directory.

```sh
lake env lean --stdin <<'LEAN'
import LeanProofs
#print axioms GaussianMidpoint.midpoint_cut_failure
#print axioms GaussianMidpoint.normalized_counterexample
#print axioms GaussianMidpoint.ambientEnergy_convex
#print axioms GaussianMidpoint.TwoFold.lattice_section
#print axioms GaussianMidpoint.TwoFold.hypograph_rational_mix
#print axioms GaussianMidpoint.TwoFold.hypograph_proper
LEAN
```
