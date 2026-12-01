# When does each primitive CRT collision first appear?

Imagine two clocks with cycle lengths $0<P<Q$. Someone lists the readings for a set of times on each clock, but does not tell you which readings go together. When can two different sets of times produce the same lists? The theorem finds the shortest time range that permits an ambiguity of each size, after excluding ambiguities that contain a smaller one. The calculation comes down to marking positions on a circle. [Full threshold](Proof.lean) · [Graph theorem](Cycle.lean)

[Illustrated paper (PDF)](paper/primitive-crt.pdf) · [LaTeX source](paper/primitive-crt.tex)

## 1. What the receiver observes

For each modulus, the receiver sees the residue of every site but loses the correspondence between the two lists. A collision is a pair of disjoint nonempty sets $U,V\subseteq\{0,\ldots,n-1\}$ that produce the same residue counts on each clock. It is *primitive* if no smaller nonempty subsets of the two sets produce the same counts. Each set has the same size $k$. Write $n_k$ for the least range length permitting such a pair. A witness whose largest time is $h$ first fits at $n=h+1$. [Formal definition](Primitive.lean)

## 2. The exact threshold

Take coprime periods $3\le p<q$ and a size $3\le k<p$. Put the $p$ row labels on a circle. For $0\le r\le p$, mark the starts

$$
S_r=\{x\in\mathbb Z/p\mathbb Z : (xq\bmod p)<r\}.
$$

Let $L_r$ be the longest run of successive distinct marks, allowing wraparound. Let $I_r$ be the most marks you can choose without choosing two neighbors on the circle. Both statistics are zero for an empty mark set. Then

$$
\boxed{n_k=2q+\min\{0\le r\le p : L_r\ge k-2\ \text{or}\ I_r\ge p-k\}.}
$$

An interior size occurs at $2q+r$ exactly when it lies in the lower range $k\le L_r+2$ or the upper range $k\ge p-I_r$. There can be a gap in the middle. At the endpoints, $n_1=pq+1$, $n_2=p+q+1$, and $n_p=p+q$. Sizes above $p$ are impossible. The executable theorem covers smaller moduli too. With reduced modulus $p=2$, size two is the full size and has threshold $p+q$. [Interior theorem](Threshold.lean) · [All sizes](Proof.lean) · [Endpoints](Endpoint.lean) · [Size two](Two.lean)

## 3. Why primitivity gives a cycle

Make a graph with rows for residues modulo $p$ and columns for residues modulo $q$. Site $j$ is an edge labelled $j$. Orient sites in $U$ from row to column and sites in $V$ from column to row. Equal multiplicities balance the incoming and outgoing degrees. Following alternating edges produces a closed trail. A repeated row or column yields a smaller balanced pair, so a primitive pair of size $k\ge2$ traces one simple cycle of length $2k$. Conversely, selecting one edge of a simple alternating cycle forces the next edge to balance the shared vertex. Continuing forces the entire pair. Lean proves both implications with the original site labels and bounds intact. [Cycle certificate](Model.lean) · [Equivalence proof](Primitive.lean)

At horizon $2q+r$, each column $j<q$ contains sites $j,j+q$, and columns $j<r$ also contain $j+2q$. Normalize the row coordinate so that $x$ represents the residue $xq\bmod p$. A site difference of $q$ gives a unit step. A difference of $2q$ gives the chord from $x$ to $x+2$, available precisely at a marked start. At $r=0$, the simple row circle has no interior cycle size. Since collisions persist as the horizon grows, this also excludes all earlier interior collisions. [Projection](Projection.lean) · [First-horizon proof](Threshold.lean)

## 4. Why the two chord tests exhaust the possibilities

Give a circle of $p$ vertices every unit edge and the chord from $x$ to $x+2$ at each marked start $x$. For $3\le k\le p$, it contains a simple cycle of length $k$ exactly when the marks support a run of $k-2$ or a nonconsecutive selection of $p-k$. This theorem is independent of arithmetic. [Cycle classification](Cycle.lean)

To see necessity, look at the rows omitted by a proposed cycle. If each omitted row has a marked predecessor and a visited successor, then all omissions are separated. Their predecessors form the required selection. Otherwise cut the circle at an omitted row failing this test. A step across the cut would require both a marked predecessor and a visited successor, so all cycle edges now lie on a line and have length at most two.

The smallest and largest visited coordinates span at least $k$ positions. For any interior coordinate $m$, deleting its vertex if present leaves a path connecting the two extremes. Some edge must cross strictly from below $m$ to above $m$. Only the chord from $m-1$ to $m+1$ can do so. The successive interior coordinates therefore force at least $k-2$ consecutive chord starts. [Cut and crossing argument](Necessity.lean)

Conversely, skip the successors of $p-k$ nonconsecutive marked starts and walk forward through the retained rows. Each gap has length one or two, and each gap of length two starts at a mark. For a run of $k-2$ marks, take its interval of $k$ rows. Visit the even offsets in increasing order, then the odd offsets in decreasing order. The two end edges join these parity paths into a simple cycle. [Both constructions](Lift.lean)

## 5. Why the row cycles lift to distinct CRT columns

A projected edge names two rows. A collision also needs a different column for every edge of the row cycle. In the construction with skipped rows, use column $a=xq\bmod p$ for the forward edge starting at $x$. The two sites are $a,a+q$ or $a,a+2q$. Distinct starting rows give distinct columns, and the mark condition $a<r$ puts every required third site below $2q+r$.

In the parity construction, each ordinary edge uses the residue of its lower offset as its column. The closing unit edge and the first chord share a lower offset. If the first chord starts at actual residue $a$, use the sites $a+p,a+p+q$ for the closure. They fit because $a<r$ and $p<q$. When $a+p<q$ the new column is at least $p$. When it wraps, its column is $a+p-q$. Adding $q$ there returns to the first row modulo $p$, so this column belongs to the predecessor of the interval start. The injective row order excludes it from the ordinary lower offsets. This proves sufficiency in the original graph. [Distinct-column lifts](Lift.lean)

## 6. Closed forms and common factors

When $q\equiv\pm1\pmod p$, the marked starts form a single cyclic interval. For $r<p$ the two capacities are $r$ and $\lceil r/2\rceil$. Consequently, for $3\le k<p$,

$$
n_k=2q+\min\{k-2,\;2(p-k)-1\}.
$$

More generally, for interior sizes $3\le k<p$ and coprime moduli, replacing $q$ by $q'>p$ with opposite residue modulo $p$ leaves the offset from $2q$ (respectively $2q'$) unchanged. At each $r>0$, the map $j\mapsto r-1-j$ preserves the active residue interval and induces a rotation between the two mark sets. [Consecutive marks](Consecutive.lean) · [Positive unit step](Proof.lean) · [Reflection law and negative unit step](Reflection.lean)

For arbitrary $0<P<Q$, write $P=gp,Q=gq$ with $g=\gcd(P,Q)$. Every alternating step preserves the site residue modulo $g$, so a primitive collision lies entirely in one class. Dividing out that class gives a collision for $p,q$. Conversely, multiplying a reduced witness by $g$ places it in class zero. Thus a finite reduced threshold $H$ becomes $g(H-1)+1$, and an impossible size stays impossible. The theorem `primitiveHorizon_spec` covers every size, including zero and one. [Dilation proof](Dilation.lean) · [All positive ordered moduli](Proof.lean)

## 7. A checked spectrum and how to compute it

For $p=11,q=13$, Lean checks the following first horizons.

| Size $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $n_k$ | 144 | 25 | 27 | 29 | 31 | 33 | 32 | 31 | 28 | 27 | 24 |

At $n=27$ only row zero has a step-two chord. Its triangle gives size three, and skipping its successor gives size ten. Exactly the sizes $2,3,10,11$ occur. Lean also checks that the size-three supports $\{0,15,24\}$ and $\{2,11,26\}$ collide and that their collision is primitive. [Table, spectrum, and concrete pair](Proof.lean)

For periods supplied in the order $0<P<Q$, the evaluator finds the first accepted $r$ by binary search in the interior-size case. One scan finds the longest consecutive run across the seam. For the packing test, any separated set omits at least one of the first and last vertices. On each remaining path, the best packing through an eligible vertex is the larger of the previous score and one plus the score two positions back. Lean proves both computations equivalent to their witness definitions. Reading the implementation gives $O(p\log p)$ elementary arithmetic and comparison operations for one query of interior size, where $p$ is the reduced smaller modulus and modular arithmetic has unit cost. Lean checks correctness, not the operation count. [Run scan](Runs.lean) · [Packing recurrence](Packing.lean) · [Search and correctness](Threshold.lean)

From the repository root, run `lake build`. The pinned toolchain is Lean 4.36.0 and the new modules import only the bundled standard library and each other. The following commands inspect the theorem and evaluate another horizon in Lean.

```lean
import LeanProofs.Research.PrimitiveCRT.Proof
open LeanProofs.Research.PrimitiveCRT

#print axioms primitiveHorizon_spec
#print axioms PrimitiveCRT.Chord.cycle_iff
#eval primitiveHorizon? 22 26 3  -- some 53
```

## 8. Related work and the novelty claim

1. **The known two-integer endpoint.** Li, Xia, Wang and Wang, *A Robust Generalized Chinese Remainder Theorem for Two Integers*, IEEE Transactions on Information Theory 62 (2016), Lemma 1 and equation (7), recall the two-integer dynamic-range formula. At two coprime moduli $3\le p<q$, their range is $p+q$. In the half-open convention used here the first failing prefix therefore has length $p+q+1$. [Li et al.](https://www.eecis.udel.edu/~xxia/Xiaoping_Li_TIT.pdf) · [Original formula, Wang et al.](https://doi.org/10.1109/LSP.2014.2322200)
2. **Multiple unknowns.** Wang et al., *Simplification on Dynamic Range of a Generalized Chinese Remainder Theorem for Multiple Integers*, INTEGERS 17 (2017), A28, Definition 1 and Example 1, use ordinary residue sets and allow two candidate supports to overlap. Section 2 develops dynamic-range bounds. Xiao, Cremers and Garg, *Symmetric Polynomial & CRT Based Algorithms for Multiple Frequency Determination from Undersampled Waveforms*, GlobalSIP 2016, retain repeated residues and reconstruct symmetric coefficients. These papers establish precedents for the observation model and the reconstruction problem. The threshold here fixes the size of a minimal disjoint ambiguity. [Wang et al.](https://math.colgate.edu/~integers/r28/r28.pdf) · [Xiao, Cremers and Garg](https://ora.ox.ac.uk/objects/uuid%3Afc0a96ce-cb08-4ed3-9fa7-81dd8094bacb)
3. **The same two moduli in an earlier example.** Arazi, *A Generalization of the Chinese Remainder Theorem*, Pacific Journal of Mathematics 70 (1977), p. 290, gives two six-element supports for moduli 11 and 13 and studies uniqueness under a span restriction. The table above gives the first common prefix for every primitive size for that pair, including $n_6=33$. [Arazi](https://msp.org/pjm/1977/70-2/pjm-v70-n2-p01-s.pdf)
4. **The underlying graphs.** Ohsugi and Hibi, *Toric Ideals Generated by Quadratic Binomials*, Journal of Algebra 218 (1999), Lemma 3.2, classify primitive even closed walks. For bipartite simple graphs their classification gives even cycles. Blanchet-Sadri, Bal and Sisodia, *Graph Connectivity, Partial Words, and a Theorem of Fine and Wilf*, Definition 4.2, join prefix sites when they agree modulo either period. This is the line graph of the incidence graph used here. Their parameter is connectivity under vertex deletion. [Ohsugi and Hibi](https://page.mi.fu-berlin.de/lapinou/lehre/ohsugiHibiQuadratic.pdf) · [Blanchet-Sadri, Bal and Sisodia](https://msuweb.montclair.edu/~bald/files/finewilf.pdf)
5. **Short chords.** Letzter, *Pancyclicity of Highly Connected Graphs*, Proposition 3.2, shortens a path by prescribed amounts using nonintersecting chords of lengths two and three. Here the converse for arbitrary placements of length-two chords gives the exact cycle spectrum, and the column lift transfers it to arithmetic prefixes. [Letzter](https://arxiv.org/pdf/2306.12579)

The candidate contribution is the exact first horizon at each primitive size, supported by the arbitrary-mark classification and the distinct-column lift. The sources examined establish several ingredients. I found no prior statement of the combined classification or the closed-form family in those sources. Publication priority remains open.
