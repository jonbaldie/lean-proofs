# Two-sided capacity constraints for shortest signed firings

This note records the pre-paper research checkpoint. For the release candidate, its decision procedure, and the current formalization boundary, see the [illustrated paper](paper/box-geodesics.pdf), [source](paper/box-geodesics.tex), and [reproduction instructions](README.md#deciding-the-graph-case). Neither this note nor the paper claims priority. The result to compare with prior work is the **equivalence between universal box-constrained geodesicity and a common vertex order**, not the one-sided buffer test, the order by itself, or nearest-integer rounding by itself. The graph-level argument below is written as mathematical prose. The release candidate now also [proves the full graph equivalence in Lean](GraphBox.lean); the reduction to `st`-numbering remains a mathematical corollary. The triple specialization and its sharpness are Lean theorems: [`two_sided_shortest_path`](TwoSided.lean) and [`locked_interior_obstruction`](HullSharpness.lean).

## Exact boundary in the degree-minus-one regime

Let `G=(V,E)` be a finite simple undirected graph and `A ⊆ V` its active vertices; the others are passive. Every connected component meeting `A` must meet `V\A`. Passive vertices receive chips but never fire. Extend any integer script `c` on `A` by zero on `V\A`, and put

```
(Fc)(v) = −d(v)c(v) + Σ_{w ∼ v} c(w).
```

An allowed generator adds `F1_v` or `−F1_v` for `v ∈ A`. For fixed nonnegative integer margins `l(v), u(v)`, ask whether **every** integer box `B = ∏[L_v,U_v]` and pair of integer rows `x,y` with `y−x=Fc` and

```
L_v + l(v) ≤ min(x(v),y(v)),     max(x(v),y(v)) ≤ U_v − u(v)
```

admits a path from `x` to `y` in `B` of unrestricted shortest length. Assume `l(v),u(v) ≥ d(v)−1` on `A`, and `l(v),u(v) ≥ ⌊k(v)/2⌋` off `A`, where `k(v)` is the number of active neighbors. These are hypotheses, not claims of optimal margins outside this regime.

**Theorem.** The universal property holds if and only if a single linear order of `A` satisfies both rules:

- If `v` has only active neighbors and `l(v)=d(v)−1`, then some neighbor is earlier than `v`.
- If `v` has only active neighbors and `u(v)=d(v)−1`, then some neighbor is later than `v`.

In particular, both tests must use the **same** order. In `p—a—b` with `p` passive, give both margins `1` at `a` and `0` at `p,b`. Each one-sided buffer passes the induced-subset test in [PriorWork.md](PriorWork.md): `a` witnesses `{a,b}`, and the singleton tests are immediate. No common order works since `b` needs `a` on both sides. For a concrete box, start at `(0,0,0)` and end at `(1,−1,0)`, with box `[0,1] × [−2,1] × [0,0]`. No move can keep `b` at zero. This separation already holds on a tree.

It also occurs without any locked active entry. Take an active clique of size `m ≥ 3` and attach a single passive leaf to an active vertex `a`. Give each active vertex both margins `d(v)−1` and the leaf both margins zero. Each one-sided test passes: `a` can be eliminated first, and in the remaining clique the internal degrees have fallen by one. But only `a` can come first or last in a common order, so no common order exists. Increasing just the upper margin of any other vertex by one makes the property hold: order `a` first, the incremented vertex last, and all others in between. Increasing just the lower margin works with the reverse order. This is an exact one-unit repair for an infinite family.

### Why the order is necessary

Grounding makes the script unique: if `Fz=0`, then `−Σ_v z(v)(Fz)(v) = Σ_{vw∈E}(z(v)−z(w))²`. Thus `z` is constant on each component and vanishes on each with an active vertex, since each has a passive vertex. Every path to `y=x+Fc` therefore has length at least `Σ|c(v)|`, which is attainable without box constraints.

Set `c=1_A`, take `x=0`, `y=Fc`, and choose `L_v=min(x(v),y(v))−l(v)`, `U_v=max(x(v),y(v))+u(v)`. A geodesic fires each active vertex once in the positive direction. At each vertex having only active neighbors the target and initial entries are both zero. If it fires before all its neighbors its entry becomes `−d(v)`, violating a lower margin of `d(v)−1`. If it fires after all of them, its entry just before its own firing is `d(v)`, violating the corresponding upper margin. The order of the geodesic meets both rules.

### Why the order is sufficient

Round `t c(v)` to a nearest integer for `0 ≤ t ≤ 1`, keeping passive coefficients zero. At a simultaneous half-integer crossing, change one coefficient at a time according to this priority:

1. Negative coefficients before positive coefficients.
2. Within either sign, larger numeric coefficients before smaller ones.
3. Equal positive coefficients in the reference order; equal negative ones in reverse.

There are finitely many crossings, each changing one coefficient by one unit toward its target. Every state, including intermediate tie states, has `q=t c+e` with `|e(v)|≤1/2` and zero error at passive vertices. Its row is `(1−t)x+t y+Fe`. The schedule uses exactly `Σ|c(v)|` moves.

At a passive vertex, `|(Fe)(v)|≤k(v)/2`; the integer row cannot cross its box boundary with the stipulated floor margin. At an active vertex, `|(Fe)(v)|≤d(v)`. Margins at least `d(v)` are safe outright. A violation at a margin of `d(v)−1` requires the whole extreme error `−d(v)` or `d(v)`, since row and box limits are integral. It also requires both endpoints to be exactly at their padded bound there (the crossing time is strictly between 0 and 1). Thus `Fc(v)=0`, there is no passive neighbor, and every local coefficient is at a half-integer tie. In the lower-bound violation, the center has error `+1/2` and every neighbor `−1/2`; in the upper-bound violation the signs reverse.

If the local coefficients are not all equal, `Fc(v)=0` supplies a smaller neighbor and a larger neighbor. If the center error is `+1/2` and its script is positive, the larger neighbor has already crossed; if its script is negative, the smaller neighbor has yet to cross. Either neighbor shares the center error.

For center error `−1/2`, if the center and the smaller neighbor are both positive, the smaller neighbor has yet to cross. If the center and the larger neighbor are both negative, the larger neighbor has already crossed. In the remaining (mixed sign) cases the smaller neighbor is negative and the larger one is positive. If both had error `+1/2`, the negative would have yet to cross and the positive would have crossed. That reverses the negative-before-positive priority. So at least one shares the center's `−1/2` error.

If the local coefficients are all equal, the earlier neighbor in the reference order shares a center error of `+1/2`; the later neighbor shares a center error of `−1/2`. For negative coefficients this is exactly why equal-coefficient ties use the reverse order. The theorem's order rules provide the required neighbor on the tight side. In both cases the extreme error would require that neighbor to have opposite error, a contradiction.

### Triple moves as a special case

Activate only the interior vertices of a path. At either passive endpoint, `k≤1`; zero padding suffices. At each interior vertex `d=2`, and left-to-right order gives the earlier and later active neighbors wherever all neighbors are active. Thus one unit of padding on *both* sides of each interior coordinate suffices, and the endpoints need no padding. This works for signed rows and for the smallest coordinatewise hull of their endpoint values, enlarged by those margins.

The old one-sided tie order does not give this result. On a five-entry row with initial row zero and interior script `(3,1,−1)`, the terminal row is `(3,−5,0,3,−1)`. At time `1/2` the one-sided order advances the first script coefficient from `1` to `2` before advancing either of the other two. The intermediate coefficient vector `(2,0,0)` puts `2` in the middle row entry even though both endpoint values there are zero. The negative-first order avoids that overshoot.

The symmetric universal margin at **each** interior vertex is sharp when the row length is at least four. Choose that vertex `v` and one adjacent interior vertex `w`, and set `c(v)=1`, `c(w)=2`, and all other coefficients zero. Then `Fc(v)=0`, so a zero-margin hull locks entry `v`. Every move centered at `v` changes that entry by two, so any path staying in the hull has net script zero at `v`, contradicting uniqueness. Even arbitrary slack at the other vertices and arbitrary detours cannot help. Rows of length at most three need no margins: there is at most one generator and repeated moves toward the target are monotone at each coordinate.

## What comparison supports (and does not support)

- [Hujter–Kiss–Tóthmérész (2017), §4](https://arxiv.org/html/1507.03209v4) bound the number of times a vertex can fire in their bounded game. The legal move rule concerns available chips. That bound is on a **script**, not an upper bound on the chip count in each intermediate row. Their maximal bounded game gives the one-sided argument in [PriorWork.md](PriorWork.md), but it does not guarantee the upper bounds for that path.
- [Postnikov–Shapiro (2004), §2](https://arxiv.org/abs/math/0301110) give the graph parking-function subset condition. This describes the one-sided elimination order. The three-vertex example above rules out using the two one-sided conditions independently.
- [Knuth, *Two-Way Rounding* (1995)](https://arxiv.org/abs/math/9504228) controls the partial sums of a single rounded vector in two prescribed orders. Here the quantity controlled is the Laplacian of a sequence of rounded vectors, and consecutive vectors must differ by a single prescribed unit move. Knuth's bounds do not give the box characterization.
- The graph ordering test is classical. Add two vertices `s,t`, the edge `st`, an edge from `s` to each vertex allowed to have no earlier neighbor, and an edge from each vertex allowed to have no later neighbor to `t`. Put `s` first and `t` last. The two rules are exactly an `st`-numbering of this augmented graph. When `A` is nonempty, its existence is equivalent to biconnectivity by the Lempel–Even–Cederbaum theorem, as cited in [Even–Tarjan, *Computing an st-numbering* (1976)](https://doi.org/10.1016/0304-3975(76)90086-4). The equivalence above transfers this test to a shortest-path question with independently padded state constraints.
- [Restricted Chip-Firing (2026), §2.1](https://arxiv.org/html/2602.16184) changes which vertex **sets** are permitted to fire and studies their toppling ideals. [Quantized Rational Chip-Firing (2026), setup](https://arxiv.org/html/2603.15451) uses “capacity” for chips sent along edges, not a bound on occupancy at a vertex in an intermediate state. Neither is a direct model match. The Markov-basis and positive-margin comparisons in [PriorWork.md](PriorWork.md) use connectivity, not unrestricted-distance preservation for this fixed generator set.

The primary text checks above and arXiv searches pairing `chip firing` with `capacity`, `upper bound`, `shortest path`, `reconfiguration`, and `box constraints` did not identify the graph-level equivalence. That search was limited; it supports the distinction from these results, not a first-in-literature claim. In particular, possible overlap with discrepancy-controlled interpolation or discrete reconfiguration outside the chip-firing literature remains open. An independent mathematical check agreed with the proof and this comparison limit. The release candidate extends this comparison to Steinitz ordering, integer-linear reconfiguration, bounded Graver fibers, and consistent digital segments. Those comparisons do not establish priority either.
