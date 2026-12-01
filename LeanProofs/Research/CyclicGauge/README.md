# Winding-selected corrosion profiles for exact elastic compliance audits

[Illustrated paper (PDF)](paper/cyclic-gauge.pdf) · [Editable LaTeX](paper/cyclic-gauge.tex)

A ring of structural inspection cells has bounded but unknown material loss. Gauges give integer lower or upper bounds on sums over overlapping arcs, in the same unit that normalizes each cell loss to `[0,1]`. The total loss is not given. To bound worst-case static compliance, check only feasible rational profiles on a finite family of grids. The signed inspection circuits select a denominator `d` and a total `k/d`, where `k` comes from the actual reported bounds. For `N` cells, `1 ≤ d < N`. The longest measured span can tighten that cutoff; a cut that touches no maximum-span gauge tightens it further. An all-but-one-cell inspection family needs the full `N−1` denominator.

The same inspection certificate works for a coupled linear elastic model with affine mode rigidity. At every retained profile, verify that the mode rigidities are nonnegative, supply an equilibrium displacement, and check that its load work stays below or equal to the limit. This bounds the trial score at *every* admissible profile; if the actual structure has equilibrium throughout the model, it bounds actual compliance. In the three-cell, two-displacement example, all binary profiles pass a `7/8` gate, but the exact worst work is `8/9` at the all-half profile.

| Statement | Lean |
| --- | --- |
| Tight circuit finds the common denominator and the total slice | [`pinned_cycle_grid`](Grid.lean) |
| Longest-arc and strict one-cut denominator bounds | [`cycleSource_le_span`, `cycleSource_lt_span_of_cut`](Winding.lean) |
| Finite numerator encoding and exact circuit-selected score audit | [`AuditGrid.encode`, `grid_dominates`, `grid_iff`, `cutoff_grid_iff`](Audit.lean) |
| Determinate reciprocal-rigidity compliance audit | [`compliance_audit_iff`](Audit.lean) |
| Coupled equilibrium compliance audit | [`coupled_audit_iff`, `equilibrium_work_audit_iff`](Elastic.lean) |
| Sharp denominator at every ring size | [`complement_sharp`](Sharp.lean) |

From the repository root:

```sh
lake build
python3 LeanProofs/Research/CyclicGauge/reproduce.py
```

The Lean theorems use exact rational arithmetic. The paper gives the corresponding real-valued argument and distinguishes the contribution from known circular-matrix graph methods and compliance convexity. The check concerns a model, not approval of a vessel. The gauge bounds, stiffness degradation model, supports and loads need independent engineering validation; fatigue, buckling, yielding and ultimate strength are not covered. Check inspection feasibility separately before reporting a pass.
