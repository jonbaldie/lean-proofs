# When does a binary inspection audit bound elastic work?

[Illustrated paper (PDF)](paper/binary-audit.pdf) · [Editable source](paper/binary-audit.tex)

For pairwise loss readings `xᵢ + xⱼ ≤ 1`, an audit of the zero-or-full loss profiles can pass even when a feasible fractional loss exceeds the work limit. In a coupled linear-elastic model with common modal leverage `α` and aggregate loss bounded by `ρ`, the binary audit is sound for every geometry and load exactly when

\[
1-\alpha \le (2-\rho)/\chi_{\mathrm f}(G).
\]

The equivalence holds for graphs with an edge and `0 < α ≤ ρ ≤ 2α`, `ρ < 1`. The sufficient half also applies outside the sharpness range under the hypotheses of `fullPass_of_binaryPass`. It can use any checked lottery with the stated vertex marginals. Nonedges must have orthogonal stiffness-loss modes in the intact work metric.

- [`Phase.lean`](Phase.lean): `sharp_fractional_coloring_phase`, `binary_audit_phase`, and `falsePass_of_strict_reverse`.
- [`ColorDual.lean`](ColorDual.lean), [`Balance.lean`](Balance.lean), and [`Flow.lean`](Flow.lean): rational optimal coloring witnesses, exchange inequality, and edge-flow realization.
- [`Example.lean`](Example.lean): a nonregular six-unit example where the binary maximum `9/20` passes the limit `91/200`, but the full maximum `6/13` fails it. [`reproduce.py`](reproduce.py) independently enumerates the binary and half-integral profiles and solves each stiffness system with exact fractions.

This is a static elastic serviceability criterion for the stated model. It does not validate an inspection, a stiffness-loss law, or a vessel; it does not address buckling, yielding, or fatigue.

Build with the repository's pinned Lean 4 toolchain: `lake build LeanProofs.Research.GaugePhase.Example`.
