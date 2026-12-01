# Lean Proofs

Mathematical problems, proofs, and counterexamples formalized in Lean 4. Each result has a plain-language walkthrough and Lean source. Lean checks the proofs, not whether a result is new to the literature.

## Results

### Research candidates

| Result | Kind | Lean source |
| --- | --- | --- |
| [When does a binary inspection audit bound elastic work?](LeanProofs/Research/GaugePhase/README.md) | A sharp fractional-coloring criterion for graph-local stiffness losses, with an exact six-unit false pass | [Illustrated paper (PDF)](LeanProofs/Research/GaugePhase/paper/binary-audit.pdf), [phase theorem](LeanProofs/Research/GaugePhase/Phase.lean), [example](LeanProofs/Research/GaugePhase/Example.lean) |
| [How much precision does an inspection summary need to preserve a worst-case loss?](LeanProofs/Research/LaminatedGauge/README.md) | An exact spectrum and sharp report spacing for coupled inspection courses; two indistinguishable reports can straddle a compliance limit | [Illustrated paper (PDF)](LeanProofs/Research/LaminatedGauge/paper/entrance-spectrum.pdf), [spectrum](LeanProofs/Research/LaminatedGauge/Spectrum.lean), [load-work example](LeanProofs/Research/LaminatedGauge/Serviceability.lean) |
| [Which hidden corrosion profiles must an elastic compliance audit check?](LeanProofs/Research/CyclicGauge/README.md) | Signed inspection circuits give an exact finite audit for coupled elastic response, with a sharp denominator cutoff | [Illustrated paper (PDF)](LeanProofs/Research/CyclicGauge/paper/cyclic-gauge.pdf), [coupled audit](LeanProofs/Research/CyclicGauge/Elastic.lean), [sharpness](LeanProofs/Research/CyclicGauge/Sharp.lean) |
| [What does a fourth stiffness reading reveal that every three-window count misses?](LeanProofs/Research/RollThree/README.md) | One aligned quartet selects the full response law on a known observation fiber, including a cubically narrowing stability band | [Illustrated paper (PDF)](LeanProofs/Research/RollThree/paper/roll-three.pdf), [inverse theorem](LeanProofs/Research/RollThree/Readout.lean), [sharp detuning scale](LeanProofs/Research/RollThree/cusp.lean) |
| [Can two indistinguishable stiffness records drive opposite ship-roll behavior?](LeanProofs/Research/RollSpectrum/README.md) | Paired finite-window statistics miss exponential instability in a linear roll model, even at arbitrarily weak stiffness contrast | [Illustrated paper (PDF)](LeanProofs/Research/RollSpectrum/paper/roll-spectrum.pdf), [growth rate](LeanProofs/Research/RollSpectrum/NormalizedRate.lean), [damping threshold](LeanProofs/Research/RollSpectrum/GuardDamping.lean) |
| [How long must a universal erasing word be?](LeanProofs/Research/UniversalEraser/README.md) | Exact minimum at every order and classification at odd orders at least five | [Illustrated paper (PDF)](LeanProofs/Research/UniversalEraser/paper/universal-eraser.pdf), [Exact.lean](LeanProofs/Research/UniversalEraser/Exact.lean) |
| [How many edges must a butterfly-preserving swap change?](LeanProofs/Research/ButterflyRewiring/README.md) | Exact connectivity cutoffs, component counts, and sharp family | [Illustrated paper (PDF)](LeanProofs/Research/ButterflyRewiring/paper/butterfly-rewiring.pdf), [Proof.lean](LeanProofs/Research/ButterflyRewiring/Proof.lean) |
| [How few edges suffice one vertex above the connectivity boundary?](LeanProofs/Research/ExtremalConnectivity/README.md) | Exact edge minimum with prescribed connectivity and independence | [Illustrated paper (PDF)](LeanProofs/Research/ExtremalConnectivity/paper/one-above.pdf), [Proof.lean](LeanProofs/Research/ExtremalConnectivity/Proof.lean) |
| [How deep can a dip in the probability of a lattice sum be?](LeanProofs/Research/ReeveTails/README.md) | A planar midpoint-ratio floor at each fixed order; one everywhere-positive three-dimensional law has ratios tending to zero at every order from two onward | [Illustrated paper (PDF)](LeanProofs/Research/ReeveTails/paper/reeve-tails.pdf), [Planar bound](LeanProofs/Research/ReeveTails/PlanarBound.lean), [fixed-law counterexample](LeanProofs/Research/ReeveTails/Proof.lean) |
| [Can adding independent lattice Gaussians destroy log-concavity?](LeanProofs/Research/GaussianMidpoint/README.md) | Full-support midpoint failure for every number of summands at least three in dimension five and up | [Illustrated paper (PDF)](LeanProofs/Research/GaussianMidpoint/paper/gaussian-midpoint.pdf), [counterexample](LeanProofs/Research/GaussianMidpoint/Proof.lean), [normalization](LeanProofs/Research/GaussianMidpoint/Normalization.lean) |
| [How much does integrality cost in a cubic moment problem?](LeanProofs/Research/PellCubic/README.md) | Unique integer optimum and exact relaxation gap on Pell families | [Illustrated paper (PDF)](LeanProofs/Research/PellCubic/paper/pell-cubic.pdf), [Proof.lean](LeanProofs/Research/PellCubic/Proof.lean) |
| [When do indistinguishable residue lists first collide?](LeanProofs/Research/PrimitiveCRT/README.md) | Exact thresholds by primitive collision size and checked evaluator | [Illustrated paper (PDF)](LeanProofs/Research/PrimitiveCRT/paper/primitive-crt.pdf), [threshold](LeanProofs/Research/PrimitiveCRT/Proof.lean), [cycle theorem](LeanProofs/Research/PrimitiveCRT/Cycle.lean) |
| [Can a graph be completed with arrows without creating strong connectivity?](LeanProofs/Research/DirectedCompletion/README.md) | Completion theorem up to threshold three; Betweenness reduction from threshold four | [Illustrated paper (PDF)](LeanProofs/Research/DirectedCompletion/paper/directed-completion.pdf), [Proof.lean](LeanProofs/Research/DirectedCompletion/Proof.lean), [solver](LeanProofs/Research/DirectedCompletion/Solver.lean) |
| [How dense can a code be if certain overlaps are forbidden?](LeanProofs/Research/RestrictedOverlap/README.md) | Sharp density convergence and a shift-identification consequence | [Illustrated paper (PDF)](LeanProofs/Research/RestrictedOverlap/paper/restricted-overlap.pdf), [Proof.lean](LeanProofs/Research/RestrictedOverlap/Proof.lean), [counterexamples](LeanProofs/Research/RestrictedOverlap/Counterexamples.lean) |
| [How many regions can four intervals with more sums than differences form?](LeanProofs/Research/FourIntervals/README.md) | At least four connected components, separated by two exact inequalities | [Illustrated paper (PDF)](LeanProofs/Research/FourIntervals/paper/four-intervals.pdf), [Connected.lean](LeanProofs/Research/FourIntervals/Connected.lean), [wall inequalities](LeanProofs/Research/FourIntervals/Proof.lean) |
| [How long does it take to omit two states of a binary automaton?](LeanProofs/Research/TwoOmissions/README.md) | Exact worst-case threshold; equality classification for even orders at least eight | [Illustrated paper (PDF)](LeanProofs/Research/TwoOmissions/paper/two-omissions.pdf), [threshold](LeanProofs/Research/TwoOmissions/Proof.lean), [equality](LeanProofs/Research/TwoOmissions/Equality.lean) |

### Extended developments

| Result | Kind | Lean source |
| --- | --- | --- |
| [What can capped transfers on one cycle compute?](LeanProofs/Research/BoundedRunCompression/README.md) · [Paper](LeanProofs/Research/BoundedRunCompression/paper/single-cycle.pdf) | Exact modular cost realization and minimizing shifts; complexity results in the paper | [Cycle budget](LeanProofs/Research/BoundedRunCompression/Cycle.lean), [modular realization](LeanProofs/Research/BoundedRunCompression/ModularCycle.lean) |
| [When can a finite schedule realize a second difference?](LeanProofs/Research/CausalFiniteInverse/README.md) | Moment obstruction and optimal schedule | [Inverse](LeanProofs/Research/CausalFiniteInverse/Proof.lean), [schedule](LeanProofs/Research/CausalFiniteInverse/Schedule.lean) |
| [Can a chip-firing star implement modular constraints?](LeanProofs/Research/ChipStock/README.md) | Exact halting criterion and a sharp delay | [Phase compilation](LeanProofs/Research/ChipStock/Phase.lean), [star](LeanProofs/Research/ChipStock/Star.lean) |
| [Can cycles close with one slope when they share repairs?](LeanProofs/Research/CoupledCycleCalibration/README.md) | A three-layer binary matching reduction and an exact exponential grid obstruction | [Illustrated paper (PDF)](LeanProofs/Research/CoupledCycleCalibration/paper/shared-repairs.pdf), [matching](LeanProofs/Research/CoupledCycleCalibration/Matching.lean), [precision](LeanProofs/Research/CoupledCycleCalibration/Precision.lean) |
| [When do token exchanges end at the same pair of bins?](LeanProofs/Research/HeterogeneousTokenCycle/README.md) | Terminal-state classification | [Proof.lean](LeanProofs/Research/HeterogeneousTokenCycle/Proof.lean) |
| [Which trial budgets allow a reversal with a prescribed margin?](LeanProofs/Research/MarginReversal/README.md) | Sharp feasibility interval | [Proof.lean](LeanProofs/Research/MarginReversal/Proof.lean) |
| [Which firing rules preserve least action?](LeanProofs/Research/NetworkLeastAction/README.md) | History-dependent bound and locality counterexample | [Proof.lean](LeanProofs/Research/NetworkLeastAction/Proof.lean) |
| [How short can a protected erasing fork be?](LeanProofs/Research/ProtectedEraser/README.md) · [Paper](LeanProofs/Research/ProtectedEraser/paper/protected-eraser.pdf) | Sharp per-target worst cases, exact two-letter costs, and run inflation | [Extremes](LeanProofs/Research/ProtectedEraser/Extremes.lean), [inflation](LeanProofs/Research/ProtectedEraser/Inflation.lean) |
| [How dense can a row be before adversarial edits break a window limit?](LeanProofs/Research/RobustWindowCapacity/README.md) | Attained capacity at full-block lengths with a cap below the window width | [Proof.lean](LeanProofs/Research/RobustWindowCapacity/Proof.lean) |
| [How large a peak can five bounded stencil outputs hide?](LeanProofs/Research/SevenReadingStability/README.md) | Parameterized sharp stability bound | [Proof.lean](LeanProofs/Research/SevenReadingStability/Proof.lean) |
| [How short can an undetected three-site correction be?](LeanProofs/Research/SparseQuadraticChecksum/README.md) | Sharp minimum-span thresholds and two collision-query slices equivalent to factoring | [Illustrated paper (PDF)](LeanProofs/Research/SparseQuadraticChecksum/paper/bounded-span.pdf), [span thresholds](LeanProofs/Research/SparseQuadraticChecksum/Span.lean), [fixed-gap theorem](LeanProofs/Research/SparseQuadraticChecksum/Proof.lean) |

### Foundations

| Result | Kind | Lean source |
| --- | --- | --- |
| [When can triple moves turn one row into another?](LeanProofs/Results/TripleMoveReachability/README.md) | Reachability criterion | [Proof.lean](LeanProofs/Results/TripleMoveReachability/Proof.lean) |
| [Why matching totals alone does not make a row reachable](LeanProofs/Results/AdjacentTransfer/README.md) | Counterexample family | [Proof.lean](LeanProofs/Results/AdjacentTransfer/Proof.lean) |
| [How much can a stencil hide a peak?](LeanProofs/Results/PeakStencil/README.md) | Sharp bound | [Proof.lean](LeanProofs/Results/PeakStencil/Proof.lean) |
| [Which three small edits can hide from two checksums?](LeanProofs/Results/SparseEdits/README.md) | Classification | [Proof.lean](LeanProofs/Results/SparseEdits/Proof.lean) |
| [Do the token bins finish the same way in every order?](LeanProofs/Results/TokenBins/README.md) | Unique terminal outcome | [Proof.lean](LeanProofs/Results/TokenBins/Proof.lean) |
| [How far apart can two erasing orders end up?](LeanProofs/Results/EraserFork/README.md) | Counterexample family | [Proof.lean](LeanProofs/Results/EraserFork/Proof.lean) |
| [Which grid points can the courier reach?](LeanProofs/Results/CourierRoutes/README.md) | Reachability and [exact flat-leg budgets under moving windows (PDF)](LeanProofs/Results/CourierRoutes/paper/flat-leg-spectrum.pdf) | [Endpoint](LeanProofs/Results/CourierRoutes/Proof.lean), [windows](LeanProofs/Results/CourierRoutes/Windows.lean) |
| [How many true flags can a majority scan miss?](LeanProofs/Results/MajorityMask/README.md) | Sharp weight bound and [Hamming packing at maximum weight (PDF)](LeanProofs/Results/MajorityMask/paper/saturated-majority-codes.pdf) | [Proof.lean](LeanProofs/Results/MajorityMask/Proof.lean), [Packing.lean](LeanProofs/Results/MajorityMask/Packing.lean), [HighDistance.lean](LeanProofs/Results/MajorityMask/HighDistance.lean) |
| [How large can a reversal of two winning rates get?](LeanProofs/Results/ReversalMargin/README.md) | Exact integer threshold ([paper](LeanProofs/Results/ReversalMargin/paper/reversal-capacity.pdf)) | [Capacity.lean](LeanProofs/Results/ReversalMargin/Capacity.lean) |
| [How high can a ramp rise under two step limits?](LeanProofs/Results/SkipStepRamp/README.md) | Attained pointwise bound | [Proof.lean](LeanProofs/Results/SkipStepRamp/Proof.lean) |

## Check the proofs

[Install Elan](https://lean-lang.org/install/) if `lake` is not on your path. Then run this from the repository root:

```sh
lake build
```

Elan selects the Lean version pinned in `lean-toolchain`. The project does not require Mathlib. A clean build can take several minutes because Lean rechecks the eraser tables and both four-interval wall certificates. Regenerating the interval certificates is optional. To inspect proof goals interactively, open the repository in VS Code with the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4).
