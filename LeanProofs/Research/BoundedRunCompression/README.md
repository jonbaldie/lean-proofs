# Minimum number of capped signed transfers on one cycle

[Paper (PDF)](paper/single-cycle.pdf) · [LaTeX source](paper/single-cycle.tex)

Each event transfers a signed amount along one edge of a simple cycle, up to that edge's cap. Only the final vertex balances constrain the schedule; there are no intermediate inventory constraints. Conservation leaves one integer circulation shift, and [`cycle_budget_iff`](Cycle.lean) gives its exact schedule cost.

[`compiled_cost`](ModularCycle.lean) checks that two edges per modular exclusion can charge one extra event when a particular residue occurs. Two cap-one edges make the cost strictly larger outside one common period than at the corresponding residue. The resulting minimizing shifts are exactly the minimum-violation residues in that period. At the baseline budget the feasible net flows correspond to residues violating no exclusion. The [worked example](CycleExample.lean) computes a six-edge cycle with exactly two feasible shifts at budget 17.

The paper derives NP-completeness, parsimonious #P-completeness for counting feasible **net flows** (not event words), and an equal-cap optimization algorithm in `O(n log n)` arithmetic operations. Those complexity and algorithmic claims are paper proofs, not Lean theorems. The closest step-cost chapter was unavailable in full, so publication priority is not asserted.

From the repository root, build the development and replay its axiom audit and finite checks:

```sh
lake build LeanProofs.Research.BoundedRunCompression.CycleExample
lake env lean LeanProofs/Research/BoundedRunCompression/paper/check.lean
python3 LeanProofs/Research/BoundedRunCompression/paper/replay.py
```

The Python replay checks small instances of the paper's reductions and the equal-cap sweep against enumeration; it is not a formal proof. From this directory, run `tectonic --only-cached --outdir paper paper/single-cycle.tex` to render the paper.

## Original scalar and vector results

Each event changes one coordinate by a signed integer. Each coordinate has its own positive cap on the size of one event. Events may be ordered however we like. What is the shortest schedule that reaches a given vector from zero?

1. First look at one coordinate. If its target has magnitude `m` and its cap is `c`, any `k` events cover at most `k * c` in magnitude. Opposite signs can only cancel, so at least `m / c` rounded up events are necessary.
2. Use as many full doses of the target's sign as possible. Add one smaller dose if there is a remainder. This reaches the target in exactly the rounded-up number; [`signed_optimal`](Proof.lean) proves both the construction and the lower bound.
3. Now filter any interleaved schedule by coordinate. Each filtered list is subject to the single-coordinate bound. The filtered lists partition the events, so their lower bounds add, regardless of how the original schedule was ordered.
4. Build an attaining schedule by concatenating the optimal single-coordinate schedules. Adding events at a different coordinate does not change the total at this one. [`vector_budget_iff`](Vector.lean) proves that a budget suffices exactly when it is at least the sum of the rounded-up coordinate costs.
5. For instance, target `(-11, 5)` with caps `(4, 3)` needs five events: three for the first coordinate (`-4, -4, -3`) and two for the second (`3, 2`). Mixing those events does not change the result or reduce the minimum.
