# Invisible sparse edits

[Reflection-symmetric support at the cap-two sparse moment threshold (PDF)](paper/reflection-threshold.pdf) · [Editable TeX](paper/reflection-threshold.tex)

## Two moments: three sites

1. Choose integer positions `i < j < k`. At those positions make corrections `x, y, z`, each chosen from `-2, -1, 1, 2`. The corrections are invisible to the plain total when `x+y+z = 0`, and to the position-weighted total when `i*x+j*y+k*z = 0`.
2. The plain total can vanish only if the corrections are a permutation of `1, -2, 1` or a permutation of `-1, 2, -1`. The correction with magnitude two is the exceptional correction.
3. If the exceptional correction is at the first or last position, the weighted equation would make that extreme position the average of the other two. Strict ordering rules that out.
4. The exceptional correction must therefore be at `j`. The weighted equation becomes `i+k = 2*j`, so the positions are evenly spaced. Conversely, evenly spaced positions and either correction pattern make both totals vanish. The theorem `invisible_iff` proves both directions.
5. For example, positions `0, 1, 2` with corrections `1, -2, 1` have plain total `1-2+1 = 0` and weighted total `0-2+2 = 0`. The theorem `example_invisible` checks this example.

[Lean proof: `invisible_iff`](Proof.lean)

## Four moments: six sites

At each of finitely many integer sites $x$, make an edit of weight $c_x$ in $\{-2,-1,1,2\}$. The support counts sites, so an edit of weight $2$ counts once. If the support is nonempty and $\sum_x c_x x^k=0$ for $k=0,1,2,3$, it contains at least six sites. The sites $(0,1,3,4,6,7)$ with weights $(-1,2,-1,-1,2,-1)$ attain the bound.

[Lean proof: `four_moments_minimum_support`](FourMoments.lean). The theorem uses a strictly increasing list of `(site, weight)` pairs, so its length is the number of distinct sites with nonzero weight.

### Why five sites cannot work

Any cubic or lower-degree polynomial has zero weighted sum, since it is a linear combination of the four moment tests. On at most four sites, pick a cubic that vanishes at every site except the first. Repeat a root or use a root off the support if needed. Its weighted sum cannot vanish.

For five sites, take the cubic with roots at the last three sites. Only the first two terms survive. The cubic takes the same sign at both sites and has strictly greater magnitude at the first: each of its three distance factors is larger there. The two weights must therefore have opposite signs, and the second must have strictly larger magnitude. Testing the cubic with roots at the first three sites gives the same constraint at the right end. Each endpoint has magnitude one and its neighbor has magnitude two. The zero moment and the nonzero middle weight then force the pattern $(1,-2,2,-2,1)$ up to overall sign.

Shift the middle site to zero and write the sites as $(-A,-B,0,C,D)$, where $A>B>0$ and $D>C>0$. The first moment gives $D-A=2(C-B)$. Factor the third moment and substitute this equality to get

$$2(C-B)\big[(D^2+DA+A^2)-(C^2+CB+B^2)\big]=0.$$

The bracket is positive, so $C=B$ and $D=A$. The second moment now gives $A^2=2B^2$. This is impossible for positive integers: both would be even, and halving them would give a smaller positive solution.

### Comparison with Prouhet–Tarry–Escott

In a Prouhet–Tarry–Escott (PTE) identity of degree three, two equal-size multisets agree on the sums of powers one through three. At each integer, subtract the multiplicity on the second side from the multiplicity on the first. This gives exactly the signed moment equations above. Common copies cancel across sides. Repeats that remain on one side contribute to the magnitude of the weight, not to the number of sites.

- The usual **ideal** objective minimizes entries per side, counting multiplicity. Four is ideal in degree three, as explained in [Choudhry, §1](https://arxiv.org/abs/1603.00206), which points to Dickson for the classical degree-three solutions. The [standard example in MathWorld, eqs. (4)–(6)](https://mathworld.wolfram.com/MultigradeEquation.html) uses $(1,5,8,12)$ and $(2,3,10,11)$. It has four entries per side but eight surviving sites and weights of magnitude one. Lean checks it in `four_moments_pte_distinct_example`.
- The six-site witness also has four entries per side: $(1,1,6,6)$ against $(0,3,4,7)$. It comes from the symmetric degree-three identity with sides $(-5,-5,5,5)$ and $(-7,-1,1,7)$, using $1^2+7^2=2\cdot5^2$. Adding two copies of $1$ to **both** sides of the six-site identity increases the raw side sizes to six and makes $1$ occur four times on the first side. It changes neither the six surviving sites nor the net weight $+2$ at $1$.
- Without the net weight cap, the fourth finite difference on sites $0,1,2,3,4$ has weights $(1,-4,6,-4,1)$ and cancels the same four moments. Lean checks it in `four_moments_five_without_cap`. Thus even after common copies are removed, minimizing sites without a cap is a different problem.

Lean checks the sharp lower bound with the cap on **net** weights. This low-order result is not the novelty claim: after the cap forces the five-site pattern, the obstruction also follows from Dickson’s centered-quadruple identity ([§35, eq. 43](https://archive.org/details/in.ernet.dli.2015.466075)). The six-site identity uses a classical construction.

## All orders on reflection-symmetric support

Suppose the **sites**, but not necessarily the weights, are invariant under reflection. For $r\ge4$, the [paper](paper/reflection-threshold.pdf) classifies when the first $r$ moments vanish on exactly $r+2$ distinct rational sites with the same weight cap. This happens exactly at $r=4$ when the three squared radii form an arithmetic progression and the weights on both sides are $(1,-2,1)$ in order of increasing radius, up to common sign. Conversely every such progression of positive rational squares gives an example. No bound on the gaps is assumed.

[Lean checks reflection rigidity and the folding identity](ReflectionCriterion.lean) on integer lists. The paper, not Lean, centers and scales rational sites, identifies the Chebyshev nodes and excludes the remaining four-square pattern. The classification combines these steps; it is not a Lean declaration. The [unrestricted research notes](ReflectionNotes.md) record the candidate weight shapes and arithmetic tests. They do not settle whether seven asymmetric sites suffice at order five.
