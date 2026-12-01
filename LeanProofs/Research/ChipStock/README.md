# Which leaf budgets realize a prescribed chip-stock crossing set?

[Illustrated paper (PDF)](paper/stock-spectrum.pdf) · [LaTeX source](paper/stock-spectrum.tex) · [Verification](paper/verification.md)

## Exact synthesis with a common leaf period

Fix a positive return multiplicity `p` and a set `A` of accepted residues modulo `p`. A star with `d > 0` leaves is to reach a leaf-stock threshold exactly at those residues in its candidate drained profile. Each leaf has one arc from the hub and `p` return arcs. A realization includes reduced leaf phases and nonnegative natural stocks for the initial hub and the threshold.

[`realizes_iff_admissible`](Inverse.lean) characterizes feasibility at **exactly** `d` leaves. Look for an integer `0 ≤ r < p` such that:

- If zero is accepted, `r < d`.
- At each cyclic edge from rejected `t` to accepted `t + 1`, `((r + t*d) mod p) + d ≥ p`.

A passing `r` gives an explicit bank. Lift each rotating residue above or below zero according to `A`, read off the number of wraps on each edge, and assign that many leaves to its phase. Every `d ≥ p` works, so the test determines the minimum number of leaves and arcs in this class. Feasibility is not monotone. [`antipodal_spectrum`](Spectrum.lean) shows that for period `2m` with `m ≥ 2` and target `{1, m+1}`, exactly the positive even budgets and the budgets greater than `m` work.

Only the **first** accepted time is a terminal hub count. The later crossings describe the candidate profile, not a continued legal schedule. The [forward dynamics theorem](Dynamics/README.md) handles arbitrary positive leaf periods and applies to every legal terminal word. The optimization here fixes a common period and permits parallel arcs; it is not an optimality statement about mixed periods or simple digraphs.

## Original modular-constraint compiler

1. **Start with rotating counters.** A counter of period `p` and phase `q` holds `(t + q) mod p` at time `t`. Put one counter at each phase. Every time step just permutes their values, so the total stays fixed.
2. **Make one residue lower the total.** To forbid residue `a`, advance the phase `p − 1 − a` by one. That counter usually gains one, but at `t mod p = a` it wraps from `p − 1` to zero. Use one above the old total as a cap. The new total equals the cap except at the forbidden residue, where it falls `p` below it. [Phase.lean](Phase.lean) checks the identity.
3. **Combine the constraints.** Build one group per forbidden residue and add the group caps to get the threshold. No group can exceed its cap or make up for another group's loss. Thus the total reaches the threshold exactly when no forbidden residue occurs. The construction uses `p` counters for each forbidden residue of period `p`.
4. **Turn counters into leaves.** Assume the list of forbidden residues is nonempty. Put one directed arc from the hub to each leaf and `p` return arcs from each leaf of period `p`. Start the leaf with its phase in chips. Give the whole graph `number of leaves + threshold − 1` chips. After a hub firing, let each eligible leaf return its chips. After `t` such rounds the leaves hold the counter values from step 1. The hub can fire again precisely when their total is below the threshold.
5. **Allow leaves to fire out of order.** The [star dynamics proof](Dynamics/Proof.lean) applies to arbitrary legal firing orders, not only to the round schedule. [Star.lean](Star.lean) combines it with the compiled counters: a stable state can be reached exactly when some time avoids every forbidden residue. Every terminal schedule fires the hub exactly as many times as the first such time.
6. **Put the first stop at the end of a period.** To require a residue rather than forbid one, forbid all the others. Require residue `p − 1` for each of several pairwise coprime periods, with at least one nontrivial constraint. At time one less than their product, all constraints hold. The checked Chinese remainder argument in [Residues.lean](Residues.lean) shows that no earlier time works. [`exact_last_hub_count`](Star.lean) gives this exact count for every terminal schedule.

**Scope and related work.** Farrell and Levine use the same hub-last principle in [*CoEulerian Graphs*](https://lionellevine.github.io/coEulerian.pdf). [Holroyd, Levine and Winkler](https://arxiv.org/abs/1511.00422v2) supply the primed-toppler synthesis from prescribed increments. [Kriebel's Lemma 2](https://aleckriebel.com/research/chip-firing-halting-simple-digraphs/paper.pdf) already gives the common-period bank with `p` counters for a prescribed nonempty crossing set. The inverse result determines which **other** counts work and accounts for the initial hub stock. Alon and Segev's [inventory staggering problem](https://web.math.princeton.edu/~nalon/PDFS/staggering1.pdf) asks for a peak-minimizing shift rather than an exact crossing set. The original compiler's delay is exact for its constructed star; it does not establish an optimal arc budget or priority for long runs.

Build both synthesis and spectrum with `lake build LeanProofs.Research.ChipStock.Spectrum LeanProofs.Research.ChipStock.Star`.
