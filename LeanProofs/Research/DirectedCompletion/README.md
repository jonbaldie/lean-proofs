# Which prescribed two-way links admit a completion?

[Illustrated paper (PDF)](paper/directed-completion.pdf) · [LaTeX source](paper/directed-completion.tex)

Give each edge of a finite simple graph $G$ both directions. Give every remaining pair exactly one direction. Can the resulting digraph avoid every $k$-strong subdigraph? A $k$-strong subdigraph has at least $k+1$ vertices and stays strongly connected after deleting fewer than $k$ vertices.

For $1\le k\le3$, **a completion exists exactly when $G$ has no $k$-connected subgraph**. For every $k\ge4$, Lean constructs a graph from an arbitrary Betweenness instance. The graph always has no $k$-connected subgraph, and **a completion exists exactly when the ordering constraints can all be satisfied**. Both statements are uniform in $k$. [Recursive theorem](Recursive.lean) · [Reduction and explicit counterexample](Proof.lean)

## A walkthrough

1. **Start with streets.** Some streets must be two-way. Every other pair of towns must receive a one-way street. If a set of at least $k+1$ towns already stays connected by two-way streets after any $k-1$ closures within it, every completion retains that set. This obstruction can occur in a small part of town, even if the whole network is disconnected.
2. **Split at a bottleneck.** Suppose the undirected graph has no such set. If it has more than $k$ vertices, deleting fewer than $k$ of them separates two nonempty sides. Put the deleted vertices in both pieces and complete each smaller piece. With $k=3$, at most two vertices are shared. There is just one possible street between them. If the pieces disagree about its direction, reverse all streets in one piece. Reversal preserves strong connectivity after every deletion.
3. **Join the two answers.** Direct every new street from the first side to the second. A candidate subdigraph using vertices exclusive to both sides loses every return route when its shared vertices are deleted. A candidate inside one piece was already ruled out there. The recursion ends when a piece has at most $k$ vertices.
4. **Use three terminals to express a choice.** At $k=4$, a piece can meet the rest of the graph in three towns, $a,b,c$. Give the piece one more outer town $w$ and three private hubs. Join each hub to all four outer towns by two-way streets. If the outer towns form a strongly connected digraph, all seven form a 4-strong witness. Even three closures cannot break it. If all hubs close, the four outer towns still connect. Otherwise a surviving hub and outer town connect every survivor.
5. **Read the order from the terminals.** Giving $w$ just the two-way edge $wa$ rules out a directed cycle on $a,b,c$. Giving $w$ the two-way edges $wb,wc$ forces $a$ to point toward both other terminals or away from both. Use the first piece on every triple. The terminal tournament is then a strict total order. For a requirement that $b$ be between $a$ and $c$, use the second piece twice, once with $a$ as the extreme and once with $c$ as the extreme. Only $b$ can be in the middle. A satisfying order also extends through every piece. Each attachment uses just its three terminals as a separator.
6. **See the change of threshold on three labels.** Asking for 1 between 0 and 2 is consistent with the order $0,1,2$. Also asking for 2 between 0 and 1 makes the two requirements inconsistent. Our construction uses six ordered-triple pieces and four extreme pieces for that second input. The three terminals and forty private vertices give a graph on 43 vertices with no 4-connected subgraph and no avoiding completion. Adding $k-4$ fresh vertices joined in both directions to all others gives such an example on exactly $k+39$ vertices.

## What Lean checks

| Result | Hypotheses and conclusion |
| --- | --- |
| `strong_iff_walks` | The directed cut test is equivalent to a directed walk between each ordered pair of survivors. Every vertex of the walk lies in the chosen subgraph and survives the deletion. [Walk proof](Order.lean) |
| `recursive_completion_iff` | For a symmetric loopless relation on a duplicate-free finite vertex list and $k\le3$, completion feasibility is equivalent to undirected avoidance. [Recursive proof](Recursive.lean) |
| `CutTree.avoidance_certificate_iff` | For any directed relation on a duplicate-free list of $N$ vertices, avoidance is equivalent to having a valid separator tree with at most $2\max(N-k,0)+1$ nodes. [Certificate](Certificate.lean) |
| `solve_spec` | For a decidable simple graph on a duplicate-free list and $k\le3$, `solve` returns an orientation satisfying both requirements, or `none` exactly when completion is impossible. [Solver](Solver.lean) |
| `gadget_forces` and `gadget_extends` | Each seven-vertex piece forces the stated terminal constraint in every avoiding completion. Every permitted assignment extends to an avoiding completion. Finite cut checks cover arbitrary subgraphs and use kernel reduction. [Gadgets](Gadgets.lean) |
| `betweenness_reduction` | For $k\ge4$, the output is simple, satisfies the undirected promise for all inputs, and is feasible iff the input is satisfiable. [Public statement](Proof.lean) |
| `matrix_size` and `matrix_entry` | The executable matrix has $N$ rows of $N$ Booleans. Its entry at $i,j$ is true iff the prescribed pair is bidirected. [Matrix](Instance.lean) |
| `extremal_transfer` | For $k\le3$, $m$ bounds the edges of every undirected avoiding graph on the given vertex set iff $\binom{N}{2}+m$ bounds the arcs of every directed avoiding graph there. [Extremal transfer](Saturation.lean) |
| `saturation_transfer` | For $k\le3$, every edge-maximal undirected avoiding graph on $N$ vertices with $e$ edges has a saturated completion with exactly $N(N-1)/2+e$ arcs. [Counting and saturation](Saturation.lean) |

The vertex list specifies the whole input graph. Relations outside the list do not affect feasibility. The witness list must be duplicate-free. Testing induced subgraphs covers arbitrary subgraphs because adding arcs preserves every required walk. The strict size condition excludes a $k$-vertex clique as a $k$-strong witness. The problem uses positive $k$. The low-threshold theorem also covers the formal $k=0$ convention in the definitions. [Definitions](Basic.lean)

The reduction takes an explicit universe of $n$ labels and a list of $m$ triples. The entries of each triple are distinct and in range. Repeated constraints, unused labels, empty lists, and universes with fewer than three labels are allowed. The construction uses all **ordered** triples of distinct labels so that the proof can index a piece by the three terminals in any order. The verified bound is

$$
N \le n + 4(n^3+2m) + (k-4).
$$

The matrix thus takes at most the square of this bound in Boolean entries. Enumerating triples and filling the matrix are polynomial operations for the explicit-universe encoding. Lean checks the output size and the yes/no equivalence. The runtime analysis is on paper. [Input and triple count](Betweenness.lean) · [Graph assembly](Assembly.lean) · [Size and entry proofs](Instance.lean)

## The executable solver

For fixed positive $k$, the cut finder tries deletion lists of length at most $k-1$. For each survivor, it repeatedly adds a surviving vertex reachable by one more arc. If the resulting set leaves another survivor outside, there is no arc out of the reached set. The two sides and the deleted vertices give the next split. If no split exists on more than $k$ vertices, those vertices themselves form a forbidden witness. A valid split allocates enough of the parent node bound to cover both children, including when a later search fails. The number of deletion lists per node is at most $1+N+\cdots+N^{k-1}$. Each candidate uses finite scans. For $k\le3$, the solver orients the resulting tree. Lean proves the search outcome, orientation correctness and separator-tree node bound, not a runtime theorem. The runtime argument assumes polynomial-time vertex equality and adjacency tests. [Cut finder](Finder.lean) · [Node budget](Certificate.lean) · [Executable solver](Solver.lean)

## Related work and the saturation spectrum

Opatrný proved NP-completeness of finding a total order satisfying in-between restrictions. The reduction above supplies the graph-specific hardness step for each fixed $k\ge4$, including on promised inputs. A completion and a separator tree give a polynomial-size certificate. Each split can be checked directly against the arcs. Together these facts give NP-completeness for fixed $k\ge4$. Bang-Jensen, Huang and Zhu study a different orientation-completion model, including spanning $k$-strong orientations of partially oriented graphs. [Henzinger, Krinninger, and Loitzenbauer](https://arxiv.org/abs/1412.6466) find maximal strongly connected components at fixed vertex-connectivity thresholds in an already specified digraph; they do not choose the missing directions. Priority for the prescribed-bidirection result is unverified. [Opatrný, *Total Ordering Problem*](https://doi.org/10.1137/0208008) · [Bang-Jensen, Huang and Zhu, *Completing orientations of partially oriented graphs*](https://arxiv.org/abs/1509.01301)

For $n\ge4$, Xu, Lai and Tian's Theorem 1.5 gives every edge count from $2n-3$ to $\lfloor5(n-2)/2\rfloor$ for edge-maximal graphs avoiding 3-connected subgraphs. The Lean transfer supplies a saturated completion for each example. Adding one missing arc to such a completion makes its pair bidirected. By edge-maximality, the enlarged bidirected graph contains the forbidden witness. [Xu, Lai and Tian, Theorem 1.5](https://math.wvu.edu/~hlai2/Pdf/Hong-Jian_Lai_Pdf/266_DAM_2020.pdf) · [Formal transfer](Saturation.lean)

Together with the published bounds, this yields the following directed arc spectrum for $n\ge4$, including both endpoints.

$$
\left[\binom n2+2n-3,\quad \binom n2+\left\lfloor\frac{5(n-2)}2\right\rfloor\right]\cap\mathbb Z.
$$

For the upper bound, any avoiding digraph contributes at most one arc per unordered pair plus one per bidirected pair. Its bidirected graph avoids 3-connected subgraphs and extends on the same vertices to an edge-maximal such graph. Wang and Tian's Theorem 3.9 supplies the directed minimum, which simplifies at $k=3$ to the left endpoint. Their §4 construction also attains the upper endpoint at both parities. It has $2(n-2)$ bidirected pairs incident with the two separator vertices and $\lfloor(n-2)/2\rfloor$ within the two-vertex blocks. This numerical interval is a deduction using those publications. Lean proves the transfer of upper bounds and of all attained edge-maximal sizes. The two published numerical inputs are used only in this deduction. [Wang and Tian, Theorem 3.9 and §4](https://arxiv.org/html/2605.01269v1) · [Xu, Lai and Tian, Theorem 1.5](https://math.wvu.edu/~hlai2/Pdf/Hong-Jian_Lai_Pdf/266_DAM_2020.pdf)

## Reproduce the checks

From the repository root, run

```sh
lake build LeanProofs.Research.DirectedCompletion.Proof
lake env lean --stdin <<'LEAN'
import LeanProofs.Research.DirectedCompletion.Proof
open DirectedCompletion
#print axioms strong_iff_walks
#print axioms recursive_completion_iff
#print axioms solve_spec
#print axioms CutTree.avoidance_certificate_iff
#print axioms Betweenness.betweenness_reduction
#print axioms Betweenness.matrix_entry
#print axioms Betweenness.promised_counterexample
#print axioms extremal_transfer
#print axioms saturation_transfer
LEAN
```

An independent exhaustive check ran the executable solver at thresholds 1, 2 and 3 on all labeled graphs of orders zero through five. Direct walk searches after deletion confirmed 1,364 returned completions and 1,936 rejections.

The package pins Lean 4.36.0 and uses its bundled library. The audited theorems use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
