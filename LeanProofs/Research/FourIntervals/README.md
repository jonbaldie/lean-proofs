# Two separating walls for four-interval sum dominance

For four intervals with successive widths and gaps `(w,a,x,b,y,c,z)`, let
`F = length(A+A) − length(A−A)`. The two separating walls are **equal outer gaps**
(`a = c`) and **equal inner widths** (`x = y`). On either wall, every configuration
has `F ≤ 0`. Thus the positive region splits into at least four connected components.
All four sign pairs occur even when every width and gap must be strictly positive.
Whether each sign pair consists of just one component is the remaining formal question.

[Illustrated paper (PDF)](paper/four-intervals.pdf) · [LaTeX source](paper/four-intervals.tex)

## Walkthrough

1. **Put the first endpoint at zero.** The eight endpoints are zero and the seven successive partial sums of the parameters. Translation shifts the sumset without changing its length and preserves the difference set. All seven parameters may vanish independently. The assertions concern the space of ordered interval presentations, with a presentation and its reversal kept distinct.

2. **Construct the two interval families.** Write the four intervals as `[lᵢ,rᵢ]`. For `i ≤ j` the sum interval is `[lᵢ+lⱼ,rᵢ+rⱼ]`. The nonnegative part of the difference interval from the later interval minus the earlier one is `[max(0,lⱼ−rᵢ),rⱼ−lᵢ]`. In particular, all four self-differences start at zero. Lean proves that membership in the ten sum intervals is equivalent to being a sum of two points of the original union. It proves the corresponding equivalence for nonnegative differences, including when consecutive endpoints coincide. Reflection supplies the negative half of the difference set. [IntervalSets.lean](IntervalSets.lean) · [EndpointGaps.lean](EndpointGaps.lean)

3. **Compute the missing lengths.** Sort starts and ends separately in each family. With `r₀ = 0`, the gap at rank `k` has width `max(0,lₖ−rₖ₋₁)`. Lean proves that every positive point inside the span and outside the closed union belongs to exactly one such open gap. It also proves that the scan adds precisely those widths. If the original span is `T`, the sum span is `2T` and the nonnegative difference span is `T`. Lean checks both spans, including attainment of their endpoints. Their contributions cancel, giving `F = 2 · differenceGapLength − sumGapLength`. `excess_eq_length_difference` identifies the checked excess with that span-minus-gaps calculation. Interpreting it as Lebesgue length over the reals uses finite additivity and the length of an interval. [EndpointGaps.lean](EndpointGaps.lean) · [Length.lean](Length.lean)

4. **Bound a whole cone at once.** The six free parameters of each wall are nonnegative weights. Each column of a seven-by-six integer matrix is a generating ray. A row dotted with the weights gives one of the seven parameters. The checker propagates lower and upper linear forms through exactly the additions, subtractions, minima and maxima used by the gap scan. For example, the coordinatewise maximum of two upper rows bounds the scalar maximum at every choice of nonnegative weights. Either lower row bounds that maximum from below. Once all entries of the upper row for `F` are nonpositive, the entire cone is certified. [Length.lean](Length.lean)

5. **Cover every point of the wall.** Pick two distinct generators `u,v` and positive integers `p,q`. Insert `pu+qv` and make two children, replacing `u` in one and `v` in the other. For old coefficients `s,t`, if `s/p ≤ t/q` then `su+tv = (s/p)(pu+qv) + (t−qs/p)v`. Otherwise keep `u` with coefficient `s−pt/q`. The unchanged coefficients stay nonnegative. The split therefore covers equality cases, faces and the origin. This is the completeness argument for the wall certificates. [Subdivision.lean](Subdivision.lean) · [WallSound.lean](WallSound.lean)

6. **Close both universal inequalities.** Start with the coordinate rays of the six-dimensional orthant and repeat the row for the equal parameter. The outer-gap tree has 1,802 leaves. The inner-width tree has 6,477. At every split Lean checks both children and their matrices. At every leaf Lean reduces the upper-bound test in its kernel. The resulting theorems are `equal_outer_gaps_nonpositive`, `equal_inner_widths_nonpositive`, and `positive_off_walls`. They quantify over every nonnegative configuration in an ordered field. Their proofs are independent of the enumeration below. [Proof.lean](Proof.lean) · [Certificate format and regeneration](walls/README.md)

7. **Separate positive configurations.** A connected subset of the positive region cannot meet both strict sides of either coordinate equality. The two sides give disjoint relatively open sets covering that subset. The four witnesses are `(3,2,2,4,1,3,3)`, `(1,2,2,5,9,9,1)`, and their reversals. Each has positive excess and lies in its own sign pair. The theorem `four_topologically_separated` proves that any preconnected subset of the nonnegative dominant region contains at most one witness. Lean uses the open-cover definition of preconnectedness in the product topology. The proof takes an open box of radius half the coordinate difference around a point on one side of a wall. Taking the union of all preconnected subsets through a point gives its component. Lean proves that this union is preconnected and that the four witness components are pairwise distinct, including in the strictly positive domain. The same signs also stay fixed along every finite chain of positive line segments. [Connected.lean](Connected.lean) · [Paths.lean](Paths.lean)

8. **Check the links from the listed rays.** For each of the 16 listed rays and its assigned witness, Lean proves that every nonzero combination with nonnegative coefficients has positive excess. The straight segment follows by taking coefficients `1−t,t` for any `0 ≤ t ≤ 1`. The proof subdivides each two-generator cone and checks a strict lower bound. [Segments.lean](Segments.lean)

9. **Prove that excess is piecewise linear.** Run the actual length formula on symbolic coordinates. At each minimum or maximum, select the branch taken at the given point and record its weak comparison of two integer linear forms. The point satisfies every recorded comparison. On the whole closed cone they define, the chosen form agrees with excess, including at ties. `finite_linear_cover` proves that a single finite family of such cones covers all points. Its proof proceeds by induction on the formula and does not enumerate the cones. [OrderCone.lean](OrderCone.lean)

10. **Connect a positive point to a generator.** Suppose a point is represented as a nonnegative combination of finitely many nonnegative generators, and excess is linear on their cone. Positive excess at the point forces positive excess at some generator. Every convex combination of the point and that generator then has positive excess. Lean proves the whole segment and the resulting polygonal path in `positive_generator_path`. To apply this to the symbolic cone from step 9, `SelectedGeneratorCover` asks for a representation of each dominant point by nonnegative generators satisfying its recorded inequalities, with every positive generator among the 16 linked rays. Lean derives the required linearity and proves `polygonalPath_iff_sameSector_of_selected_generators`. The remaining hypothesis is the generator cover. [ConePath.lean](ConePath.lean)

11. **Keep paths inside the strictly positive orthant.** If every coordinate changes by at most `e`, each of the eight endpoints changes by at most `7e`. Each endpoint of a sum or difference interval changes by at most `14e`, sorting preserves this bound, and summing ten gap widths costs at most `280e` per family. Consequently `|F(p)−F(q)| ≤ 840e`. Given any continuous dominant path `p(t)` in the closed orthant with strictly positive endpoints, add the same amount `min(t, 1−t, F(p(t))/1680)` to every coordinate. This fixes both endpoints, makes every interior coordinate positive, and leaves at least half of the original excess. Lean proves continuity and strict positivity of the new path on the closed unit interval in `inward_path`. It also proves that each polygonal path gives a continuous path and that the same endpoints can be joined in the strict domain. [Continuity.lean](Continuity.lean) · [Interior.lean](Interior.lean) · [ContinuousPath.lean](ContinuousPath.lean)

## Evidence for the exact count

Independent code rebuilds the endpoint-equality normals from the eight endpoint forms. It removes duplicate normals and comparisons of fixed sign, then includes the seven coordinate facets. For each six-row subset of the resulting 73 normals it computes the signed six-by-six minors. A nonzero cofactor vector with a consistent sign yields a nonnegative ray. The code divides by the coordinate gcd and deduplicates the results. A separate scalar interval-union sweep measures each ray. [Enumeration](certificates/intersections.cpp) · [Regenerator](certificates/regenerate.py)

| Exact enumeration output | Count |
| --- | ---: |
| Primitive rays | 24,699 |
| Rays on the outer-gap wall | 2,783 |
| Rays on the inner-width wall | 3,721 |
| Rays on both walls | 335 |
| Positive rays | 16 |

The saved record gives the coordinate tuple, both lengths, the witness and the exact rational excess at every interior endpoint-order crossing for each positive ray. The smallest recorded segment excess is `1/5`. The 16 listed links have separate Lean proofs. The assertion that the list exhausts all positive extreme rays is an external computation. [Exact certificate summary](certificates/summary.json)

The proposed upper bound for the real parameter space uses the simplex where the seven coordinates sum to one. The conditional Lean theorem over an ordered field classifies polygonal connections. Over the reals those paths have connected images; this does not hold over every ordered field. Each closed endpoint-order cone cuts out a polytope on which `F` is linear. A positive point must have a positive vertex among those in a convex decomposition, and the segment to that vertex stays positive. Normalizing a positive ray only scales it, and the certified links allow arbitrary positive scaling. Lean proves that the symbolic comparisons give a finite cover on which excess is linear. The missing geometric certificate must exhibit generating rays that represent every dominant point in a suitable cone and prove that each positive generator is one of the 16 listed rays. The identification of the symbolic comparisons with the externally generated arrangement of 73 normals has also not been checked. For a direct formalization of the enumeration, every vertex must be shown to lie on six independent normals, and every such choice must have a checked outcome (singular, outside the orthant, or a recorded primitive ray). Step 11 proves that any resulting continuous path between strictly positive endpoints can be kept entirely in the interior.

## Related work

Steven J. Miller and Carsten Peterson introduced the endpoint-order cones for finite unions of real intervals. After translating the first endpoint to zero, our widths and gaps give coordinates for their free cube model up to translation. Their Theorem 1.2 proves that sum-dominant examples exist with $n$ intervals exactly when $n\ge4$. Taking successive differences of the fifth column of their equation (4.3) gives the listed ray $(2,1,1,3,0,2,2)$. Question 6.4 asks whether the region is connected and, if it is disconnected, how many components it has. The two wall inequalities give a lower bound of four for the first nonempty case. [A Geometric Perspective on the MSTD Question, Theorem 1.2 and Question 6.4](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/geometric_perspective.pdf)

Torin Greenwood, Jonathan Kariv and Noah Williams also enumerate feasible orders of pairwise sums of endpoints. Their application counts monochromatic three-term arithmetic progressions in block colorings. Section 4.2 describes the related linear-inequality search and its connection to Miller and Peterson. [From Discrete to Continuous, §4.2](https://wiredspace.wits.ac.za/server/api/core/bitstreams/1a14b8f4-a122-4a44-8a5b-ca8331c2222a/content)

## Reproduce

From the repository root, run the project build and the independent enumeration.

```sh
lake build
python3 LeanProofs/Research/FourIntervals/certificates/regenerate.py
```

The Python command requires a C++17 compiler and compares the regenerated summary byte-for-byte with the stored JSON. Add `--rays /tmp/four-rays.txt` to retain the sorted primitive rays. See the wall instructions to regenerate both subdivision files and compare them. To force fresh kernel checks of edited certificate data with an existing Lake build, run these two commands. [Wall generation](walls/README.md)

```sh
lake env lean LeanProofs/Research/FourIntervals/GapWall.lean
lake env lean LeanProofs/Research/FourIntervals/WidthWall.lean
```

To audit proof dependencies after the build, inspect the universal walls, the component lower bound, and the conditional upper bound.

```sh
lake env lean --stdin <<'LEAN'
import LeanProofs
#print axioms FourIntervals.gapsChecked
#print axioms FourIntervals.widthsChecked
#print axioms FourIntervals.positive_off_walls
#print axioms FourIntervals.Paths.four_distinct_nonnegative_components
#print axioms FourIntervals.Paths.four_distinct_strict_components
#print axioms FourIntervals.Paths.polygonalPath_iff_sameSector_of_selected_generators
LEAN
```

Both subdivision certificates use only `propext`. The downstream theorems also use Lean's standard `Classical.choice` and `Quot.sound`. Replacing the whole outer-gap subdivision with one leaf made the kernel reject the proof at the leaf's upper-bound check.
