# The fewest edges one vertex above the connectivity boundary

[Illustrated paper (PDF)](paper/one-above.pdf) · [LaTeX source](paper/one-above.tex)

For $n>k\ge1$, let $f(n,\alpha,k)$ be the fewest edges in a finite simple undirected graph on $n$ vertices that stays connected after deleting any set of fewer than $k$ vertices and whose largest independent set has exactly $\alpha$ vertices. For every $k\ge 3$ and $2\le\alpha\le k+1$, Lean proves

$$
f(k+\alpha+1,\alpha,k)=\left\lceil\frac{k(k+\alpha+1)}{2}\right\rceil.
$$

In particular, $f(2k,k-1,k)=k^2$ for every $k\ge4$. At the preceding order Das and Gupta proved $f(2k-1,k-1,k)=k^2-1$. One extra vertex raises the actual minimum by just one edge and restores equality with the degree bound. [Lean theorem](Proof.lean) · [Das and Gupta, Corollary 3.3](https://arxiv.org/html/2608.18828#S3)

## The result in five steps

1. Think of vertices as towns and edges as direct roads. We want people to be able to travel between any two remaining towns after fewer than $k$ towns close. We also require a group of $\alpha$ towns with no direct roads between them. Every larger group must contain a directly linked pair.
2. Each town needs at least $k$ neighbours. Otherwise, closing all its neighbours would isolate it while another town stayed open. Counting neighbours at both ends of each road gives at least $kn/2$ roads. The count rounds up because it is a whole number.
3. For $k=4$ and $\alpha=3$, start with five towns on the path `4, 0, 3, 1, 2`. Add three towns with no roads to each other. Join each new town to four path towns, skipping respectively 0, 1 and 3. Each internal path town gains two roads and each endpoint gains three. Every town now has four neighbours. The four path edges and twelve new edges give sixteen, exactly the lower bound.
4. In that example the three new towns form an independent set. Taking one of them leaves just its skipped town available on the path. The path itself admits at most three independent towns. So the largest independent set really has size three. The general proof also checks every possible deletion, including deletions that remove the entire designated independent set.
5. For larger parameters, label the original $k+1$ towns around a circle. A rule using the sum of two labels chooses their roads and tells each of the $\alpha$ new towns which road to skip. Every town then has degree $k$, with one extra neighbour at one town precisely when $k$ and $\alpha$ are both odd. For instance, $(k,\alpha)=(5,3)$ gives eight towns of degree five and one of degree six, hence 23 edges.

## The graph and its proof

Write $L=k+1$ and $I=\{0,\ldots,\alpha-1\}$. The vertices comprise an independent set $S$ labelled $0,\ldots,\alpha-1$ and a set $R$ labelled by the residues modulo $L$. Distinct $x,y\in R$ are adjacent exactly when $(x+y)\bmod L\ge\alpha$. For $s\in S$ insert every edge to $R$ except the one to $p(s)$. With $b=\lceil\alpha/2\rceil$, the omission map is

$$
p(s)=\begin{cases}
s & s<b,\\
\lceil L/2\rceil+s-b & s\ge b.
\end{cases}
$$

**Degrees.** For a fixed $x\in R$, exactly $\alpha$ labels $y$ give $x+y\in I$ modulo $L$. If this count includes $x$, it has already excluded the loop. Otherwise we must also discard $x$. This accounts for every internal degree. Each omitted cross edge costs its endpoint one neighbour. The two intervals in $p$ select exactly the needed endpoints, except that when $L$ is even and $\alpha$ is odd there is one more solution of $2x\in I$. That vertex has degree $k+1$ and label $(k+\alpha)/2$. Every other vertex has degree $k$. [Degree calculation](Remainder.lean)

**Independence.** Suppose $A\subseteq R$ is independent and $|A|>\alpha$. For each $x\in A$, all of $A\setminus\{x\}$ must fit among the $\alpha$ labels $y$ with $x+y\in I$. Hence they fill those labels exactly. The residues 0 and 1 belong to $I$, so the reflections $x\mapsto-x$ and $x\mapsto1-x$ preserve $A$. Composing them gives the step $x\mapsto x+1$, so $A$ contains the whole circle. At $x=0$ the first reflection gives 0 again, yet its image must belong to $A\setminus\{0\}$. This contradiction bounds $|A|$ by $\alpha$. A mixed independent set has at most one vertex from each side because $p$ is injective. The side $S$ attains the bound. [Remainder proof](Interval.lean) · [Whole-graph proof](Join.lean)

**Cuts inside the circle.** Suppose disjoint nonempty sets $A,B\subseteq R$ have no edge between them. Every cross sum lies in $I$. When $\alpha<L$, enlarge the interval by one residue at a time. Each time, adjoin one new successor $x+1$ of a vertex $x\in A$. Such a successor exists because a nonempty set closed under successors is the whole circle, and then its sums with any fixed member of $B$ would include every residue. Increasing the allowed interval by one keeps every new cross sum inside it. At interval length $L-1$, the enlarged $A$ is disjoint from $\{L-1-y:y\in B\}$, so their combined size is at most $L$. Subtract the $L-1-\alpha$ vertices added to obtain $|A|+|B|\le\alpha+1$. When $\alpha=L$, disjointness itself gives $|A|+|B|\le L$. [Interval cut bound](Interval.lean)

**Cuts in the whole graph.** Disconnection after fewer than $k$ deletions would give two nonempty surviving sides with no edge between them and at least $\alpha+2$ vertices in total. A singleton side is impossible by the degree bound. The preceding argument handles sides contained in $R$. Otherwise, a side with a vertex of $S$ permits at most one opposite vertex of $R$. If both sides have size at least two, each must then contain a vertex of $S$. With at most one surviving $R$ vertex in total the two sides contain at most $\alpha+1$ vertices. With two surviving $R$ vertices the omissions force exactly one $S$ vertex and one $R$ vertex per side. Four vertices are too few when $\alpha\ge3$. When $\alpha=2$, the omitted labels are 0 and $\lceil L/2\rceil$. Their sum gives an edge because $L\ge4$. Finally, deleting the $k$ neighbours of any vertex of $S$ isolates it. The connectivity is exactly $k$. [Cut proof](Join.lean) · [Deletion and exact connectivity theorems](Proof.lean)

## Related literature and scope

- Bougard and Joret's Conjecture 1 proposes the same edge count for the larger range $2\alpha\le n\le k\alpha$ under its admissibility conditions. Section 6 already treats $n\le2\alpha$, which includes the entire endpoint $\alpha=k+1$ here. It also covers $n=k\alpha$, giving the numerical minimum for $(n,\alpha,k)=(6,2,3)$. [*Turán's theorem and k-connected graphs*, §6](https://gjoret.be/papers/turan.pdf)
- Das and Gupta determine the preceding order $n=k+\alpha$ for $k\ge3$ and $2\le\alpha\le k$. Their Theorem 3.1 forces every vertex in a maximum independent set to join to all $k$ vertices outside it. Here there are $k+1$ outside vertices, which is exactly what permits an omission. Their Proposition 4.1 also gives the triangular prism for $(n,\alpha,k)=(6,2,3)$, an overlap with the present slice. [*Counterexample to the Bougard–Joret Conjecture*, §§3–4](https://arxiv.org/html/2608.18828)
- Harary constructs minimum-size graphs of prescribed connectivity without a prescribed independence number. Grynkiewicz, Lev and Serra determine the connectivity of addition Cayley graphs on finite abelian groups. The internal graph on $R$ is a loopless instance of their adjacency rule. The present proof couples it to a prescribed independent set and counts the effect of every omitted edge. [Harary, 1962](https://pmc.ncbi.nlm.nih.gov/articles/PMC220921/) · [Grynkiewicz, Lev and Serra, 2009](https://doi.org/10.1016/j.jctb.2008.06.003)
- Didin's September 2026 preprint proves the lower bound $t(n,\alpha)+\lceil k\alpha/2\rceil$ for $n>k\alpha$, where $t(n,\alpha)$ is the edge count of a balanced union of $\alpha$ cliques. The cyclic construction handles the interior slice $n=k+\alpha+1$, $3\le\alpha\le k$. The endpoint $\alpha=2$ follows from cycle complements, and $\alpha=k+1$ is Bougard and Joret's $n=2\alpha$ case. Didin and Malyshev's separate note states the same main bound on its accessible first page. Its corollaries were not available to check, so the paper does not assert priority for the formula. [Didin, Theorem 9](https://zenodo.org/records/22831382) · [Didin and Malyshev](https://doi.org/10.4213/rm10305) · [Paper](paper/one-above.pdf)

## Exact Lean statements and verification

All names below belong to `ExtremalConnectivity`. `Attainable n a k e` requires a complete, duplicate-free enumeration of the vertex type, exactly `n` vertices, connectivity at least `k`, independence number exactly `a`, and exactly `e` edges.

| Theorem | Statement |
| --- | --- |
| `Graph.edge_lower_bound` | Every $k$-connected graph of order $n$ has at least $\lceil kn/2\rceil$ edges. |
| `minimum_edges` | For $k\ge3$, $2\le a\le k+1$, $n=k+a+1$ and $m=\lceil kn/2\rceil$, `Attainable n a k m ∧ ∀ e, Attainable n a k e → m ≤ e`. |
| `construction_spec` | The specified graph on $S\sqcup R$ is $k$-connected, has independence number $a$, has every degree at least $k$, and has $m$ edges. |
| `construction_degree` | Each vertex has degree $k$, except the vertex in $R$ labelled $(k+a)/2$ when both $k$ and $a$ are odd. Its degree is $k+1$. |
| `construction_survives` | For any deleted list of length less than $k$, any two undeleted vertices are joined by a walk using only undeleted vertices. |
| `construction_connectivity_exact` | The construction is $k$-connected and fails $(k+1)$-connectivity. |
| `one_above_counterfamily` | For every $k\ge4$, $k^2$ is attainable and minimal at $(n,a,k)=(2k,k-1,k)$. |

Run `lake build` from the repository root. The package pins Lean 4.36.0 and uses the bundled Lean library. To repeat the axiom check after building, run

```sh
lake env lean --stdin <<'LEAN'
import LeanProofs.Research.ExtremalConnectivity.Proof
open ExtremalConnectivity
#print axioms minimum_edges
#print axioms construction_degree
#print axioms construction_survives
#print axioms construction_connectivity_exact
LEAN
```

The listed dependencies are `propext`, `Classical.choice`, and `Quot.sound`. [Public statements](Proof.lean) · [Graph definitions and handshaking proof](Graph.lean)
