# LaminatedGauge: exact entrance-loss spectra

[Illustrated paper (PDF)](paper/entrance-spectrum.pdf) · [Editable LaTeX](paper/entrance-spectrum.tex)

An open stack of `L` inspection courses has `n+1` bounded loss cells per course. Each reading sums all but one cell in its own course and adds the next course’s reference cell (zero at the end). The caps are optional integer lower and upper bounds, expressed in the same normalized units as losses in `[0,1]`.

**Exact spectrum.** Across all nonempty band records, the possible worst-case losses in the first reference cell are exactly the points `m/d` with `0 ≤ m ≤ d` and `d` a product of `L` factors from `[1,n]`. Every point remains possible when all readings must have both bounds exactly one unit apart. This classifies maxima, not just denominators of vertices. For `n ≥ 2`, the closest distinct maxima are exactly `1/[n(n−1)]^L` apart. An approximate scalar report identifies the maximum across records exactly when its absolute error bound is strictly below half that spacing. The resolution applies to a reported worst-case result, not to raw probe precision.

**Serviceability example.** With four cells per course and two courses, explicit width-one records have worst-case losses `2/9` and `1/4`. Both can report `17/72` at error radius `1/72`. For a unit-load spring of rigidity `2 − loss`, the exact worst-case work values `9/16` and `4/7` lie on opposite sides of the same `72/127` limit. An auditor should retain the record or an error interval and withhold a pass when the threshold comparison is unresolved. The paper gives the bands; the replay checks them over the exact finite grid. A separate three-cell example shows an undersized grid missing a genuine threshold crossing despite containing a feasible binary profile.

**Proof.** An active-row argument reduces a chord-no-peak score to a pinned profile. Eliminating one course either contributes a slope to a reference path, contributes an internal reconstruction divisor, or needs neither; it never contributes both. An alternating upper/lower gauge contrast then realizes every product-grid target with unit-width bands. Comparing common multiples and constructing a Bézout pair gives the sharp spacing. See the paper for related work and what is specific to this geometry.

| Lean declaration | Result |
| --- | --- |
| [`grid_audit_iff`](Audit.lean) | Exact finite certification for scores dominated by one endpoint of every feasible chord |
| [`entrance_spectrum`, `entranceMaximum_realize`](Spectrum.lean) | Classification and width-one realization |
| [`entrance_resolution`, `entrance_reports`](Spectrum.lean) | Sharp spacing and unique-report criterion |
| [`report_can_hide_threshold_crossing`](Serviceability.lean) | Shared report with opposite model dispositions |
| [`false_pass`](Example.lean) | Nonvacuous false pass under a too-small grid cutoff |

From the repository root run `lake build` (pinned Lean 4.36.0; Std only) and `python3 LeanProofs/Research/LaminatedGauge/reproduce.py`. Lean checks rational profiles and scores; the paper explains the real-valued extension. A model pass requires feasibility as well as a sound score threshold. This is a static elastic model, not validation of a stiffness law, actual survey procedure, or vessel safety. It does not cover fatigue, buckling, yielding, or ultimate strength.
