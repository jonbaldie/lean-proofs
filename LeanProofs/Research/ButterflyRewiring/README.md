# How many edges must a butterfly-preserving swap change?

[Illustrated paper (PDF)](paper/butterfly-rewiring.pdf) · [LaTeX source](paper/butterfly-rewiring.tex)

Take four labeled left vertices, each of degree $S$, and $2S$ labeled right vertices, each of degree two. Fix the number $B$ of butterflies, the copies of $K_{2,2}$. The graphs satisfying these conditions form a *fiber*. A move removes distinct edges and permutes their right endpoints. Each new edge must be absent from the old graph, and each intermediate graph must stay in the fiber. The cutoff is the least budget that lets every graph reach every other by a sequence of such moves.

For a nonempty fiber with $S>0$, list all nonnegative integer triples satisfying

$$
a\le b\le c,\qquad a+b+c=S,\qquad a^2+b^2+c^2=B+S .
$$

Order them by the median $b$. Let $D$ be the largest gap between consecutive medians, taking $D=0$ for a single triple. Let $L=\min(b-a)$ and $U=\min(c-b)$. The exact cutoffs are

| Graphs being connected | Least sufficient move budget |
| --- | --- |
| Labeled graphs | $2\max(1,D,L,U)$ |
| Isomorphism classes under independent relabeling of the two shores | $2D$ |

The public statements quantify over positive-size swaps of actual edges. For an empty fiber or degree zero, the labeled cutoff is zero under the pairwise definition of connectivity. The function `cutoff S B` computes the formula using triples alone. [Labeled theorem](Proof.lean) · [Isomorphism-class theorem](Isomorphism.lean)

For example, $S=6$ and $B=12$ give exactly $(1,1,4)$ and $(0,3,3)$. The medians are 1 and 3. Each adjacent-coordinate gap vanishes at one of the two triples, so both cutoffs are 4. For $S=2$ and $B=2$, the only sorted triple is $(0,0,2)$. There is one isomorphism class, yet its labeled realizations require budget 4.

## Proof walkthrough

1. **Recover the graph from its pair types.** A right label chooses two of the four left vertices. The four degree equations force opposite pairs to occur equally often. For instance, the multiplicities of $AB$ and $CD$ coincide. Call the three opposite-pair multiplicities $x,y,z$. Each left degree is $x+y+z$. Two right labels form a butterfly exactly when they choose the same pair, so $B=2\binom{x}{2}+2\binom{y}{2}+2\binom{z}{2}$. This gives the two equations above. Every solution has a labeled realization. [Degree and butterfly identities](Fiber.lean) · [Realization](Transport.lean)

2. **Find the smallest edge difference between multiplicity triples.** For ordered triples $s,t$, the least number of old edges absent from the new graph among all choices of representatives is $\lVert s-t\rVert_1$. For distinct triples in the same fiber this is the cost of a cheapest single swap; equal triples can use identical representatives and need no swap. Count labels assigned to a pair type whose old multiplicity exceeds its new one. Each surplus label must change at least one edge. To attain the bound, keep the common multiplicities in place and assign the surplus labels to deficit types. Types in different perfect matchings of four vertices share one endpoint. Each reassignment therefore costs exactly one edge. Equal degrees give a permutation matching the removed and fresh edge incidences, and absence of every fresh edge in the old graph rules out a fixed point. [Exact move cost](Transport.lean) · [Edge permutation witness](Incidence.lean)

3. **Connect label assignments.** Exchanging two labels whose types share a left vertex costs two edges. If two types are opposites, a type from another matching can occupy a third label and mediate their exchange. When only one matching occurs, the ordered triples are the permutations of $(0,0,S)$. Changing matchings costs $2S$, enough to exchange opposite labels when $S\ge2$. At $S=1$, a path through a second matching exchanges the labels with budget two. At budgets zero and one every graph stays fixed. [Label exchanges](Labels.lean) · [Single-matching case](Relabel.lean) · [Lifting paths to swaps](Lifting.lean)

4. **Read the distance from the median.** Between two sorted triples with equal sum and sum of squares, increasing the median can only decrease the two extremes. The sum equation then gives distance twice the median increase. Permuting coordinates cannot lower that distance. Every path crossing a consecutive median gap of width $g$ needs a step of size at least $2g$, and visiting consecutive triples attains this bound. The six coordinate orders are exactly the orders induced by relabelings of the four left vertices. This proves the isomorphism-class cutoff. [Geometry](Geometry.lean) · [Consecutive medians](Medians.lean) · [Graph isomorphism](Isomorphism.lean)

5. **Recover the two label-order obstructions.** Below $2L$, the position of the smallest coordinate cannot change along a path. Below $2U$, the position of the largest cannot change. At the stated cutoff, travel to a triple attaining $L$, interchange its two smaller coordinates, and return along the permuted path. A triple attaining $U$ allows the other adjacent interchange. These two operations generate all six orders. Combining them with the label exchanges proves necessity and sufficiency. [Lower bounds](Walls.lean) · [Paths realizing the interchanges](Chambers.lean)

6. **Count components below the cutoff.** Suppose $B+S<S^2$ and $q\ge2$. Split the list wherever a consecutive median gap exceeds $q/2$. Within each block test whether some triple satisfies $b-a\le q/2$ and whether some triple satisfies $c-b\le q/2$. If neither test passes the block has six labeled components. If exactly one passes it has three. If both pass it has one. The proof supplies one graph per component and shows that every graph in the block reaches exactly one representative. [Median blocks and coordinate orders](Components.lean) · [Labeled component classification](ComponentLifting.lean)

7. **Attain the universal fraction.** Every pair of sorted triples in the fiber has median difference at most $S/3$. Thus budget $\lfloor 4S/6\rfloor$ suffices up to isomorphism, and the graph has $4S$ edges. For $m=2^k$, set $S=6m$ and $B=18m^2-6m$. Squares modulo four force all three coordinates to be even at each descent. At the base, the only sorted triples are $(1,1,4)$ and $(0,3,3)$. Scaling back gives $D=2m$ and $L=U=0$. Both cutoffs are exactly $4m=|E|/6$ for every $k\ge0$. [Descent](Dyadic.lean) · [Sorted classification and bound](Sharp.lean) · [Sharp thresholds for graph swaps](Proof.lean)

8. **Check the graph support.** Whenever $B+S<S^2$, two different perfect matchings occur with positive multiplicity. Together they connect the four left vertices, and every right vertex meets the connected left shore. In particular, every graph in the sharp dyadic fiber is connected as an undirected graph. With only three left vertices and right degree two, the three left degrees determine all pair multiplicities, even when those degrees differ. Thus four is the smallest left shore on which this obstruction between isomorphism classes can occur. [Connected support and three-vertex rigidity](Support.lean)

## Related work

Giulia Preti, Gianmarco De Francisci Morales, and Matteo Riondato proved that no fixed move size connects every bipartite fiber with prescribed degrees and butterfly count. Their Definition 3 specifies the swap used here. Their Theorem 1 gives a family for which any path requires an arbitrarily large move, even when the target may be relabeled. Appendix C states the direct swap result for the edge difference. The paper gives a self-contained proof by aligning slots by left endpoint, then matching right endpoints to obtain the permutation. Those results supply the move model and the earlier unboundedness theorem. [*Physical Review E* 109, L053301 (2024)](https://journals.aps.org/pre/abstract/10.1103/PhysRevE.109.L053301) · [Definition 3, Theorem 1, and Appendix C](https://arxiv.org/html/2308.10838v3)

The comparison here concerns the value of the least sufficient budget for **each** fiber in the four-left-vertex regular class. The formulas also distinguish the cost of connecting labeled graphs from that of connecting their isomorphism classes. The sharp fraction $1/6$ applies to the quotient throughout this class. It also holds with equality for labeled graphs in the dyadic family. Connectivity gives no mixing-time estimate. Priority for the formulas across the wider literature remains unestablished.

Graham Jameson studies the same sum and sum-of-squares constraints and gives the pair $(1,1,4)$ and $(0,3,3)$ as the complete integer classification at sum six and square sum eighteen, up to permutation. Jameson also proves that the extremes move together and the median moves in the opposite direction. The common sum then makes the sorted arithmetic distance twice the median separation. The rewiring result realizes that distance as the exact swap cost between isomorphism classes and uses the pair as the base case for a family with an exact graph connectivity cutoff. [Jameson, *Mathematical Gazette* 106 (2022), Examples 1–2 and the interweaving argument](https://eprints.lancs.ac.uk/id/eprint/152960/1/equalsums.pdf)

Persi Diaconis and Bernd Sturmfels characterize move sets connecting all fibers of a fixed linear statistic through generators of a toric ideal. In the matching-multiplicity coordinates here, the butterfly constraint fixes a quadratic statistic. The exact budget uses the geometry of its intersection with a plane and the cost of restoring individual graph labels. [Diaconis and Sturmfels, *Annals of Statistics* 26 (1998), §3.1, Theorem 3.1](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Diaconis/Diaconis8.pdf)

## Reproduce

Run `lake build` from the repository root. The pinned toolchain is Lean 4.36.0 and the development uses its standard library. An importing file can check the example and inspect the main proof dependencies directly.

```lean
import LeanProofs.Research.ButterflyRewiring.Proof

open ButterflyRewiring

example : cutoff 6 12 = 4 := by decide
#print axioms exact_cutoff
#print axioms unlabeled_cutoff
#print axioms graph_block_component_representatives
#print axioms dyadic_swap_cutoff
#print axioms dyadic_unlabeled_cutoff
```
