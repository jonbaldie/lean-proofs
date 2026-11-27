# Lean Proofs

Original mathematical problems, proofs, and counterexamples formalized in Lean 4. Each result has a plain-language walkthrough and Lean source.

## Results

| Result | Kind | Lean source |
| --- | --- | --- |
| [When can triple moves turn one row into another?](LeanProofs/Results/TripleMoveReachability/README.md) | Reachability criterion | [Proof.lean](LeanProofs/Results/TripleMoveReachability/Proof.lean) |
| [Why matching totals alone does not make a row reachable](LeanProofs/Results/AdjacentTransfer/README.md) | Counterexample family | [Proof.lean](LeanProofs/Results/AdjacentTransfer/Proof.lean) |
| [How much can a stencil hide a peak?](LeanProofs/Results/PeakStencil/README.md) | Sharp bound | [Proof.lean](LeanProofs/Results/PeakStencil/Proof.lean) |
| [Which three small edits can hide from two checksums?](LeanProofs/Results/SparseEdits/README.md) | Classification | [Proof.lean](LeanProofs/Results/SparseEdits/Proof.lean) |
| [Do the token bins finish the same way in every order?](LeanProofs/Results/TokenBins/README.md) | Unique terminal outcome | [Proof.lean](LeanProofs/Results/TokenBins/Proof.lean) |
| [How far apart can two erasing orders end up?](LeanProofs/Results/EraserFork/README.md) | Counterexample family | [Proof.lean](LeanProofs/Results/EraserFork/Proof.lean) |
| [Which grid points can the courier reach?](LeanProofs/Results/CourierRoutes/README.md) | Reachability criterion | [Proof.lean](LeanProofs/Results/CourierRoutes/Proof.lean) |
| [How many true flags can a majority scan miss?](LeanProofs/Results/MajorityMask/README.md) | Sharp bound and hidden payloads | [Proof.lean](LeanProofs/Results/MajorityMask/Proof.lean) |
| [How large can a reversal of two winning rates get?](LeanProofs/Results/ReversalMargin/README.md) | Sharp counterexample family | [Proof.lean](LeanProofs/Results/ReversalMargin/Proof.lean) |
| [How high can a ramp rise under two step limits?](LeanProofs/Results/SkipStepRamp/README.md) | Attained pointwise bound | [Proof.lean](LeanProofs/Results/SkipStepRamp/Proof.lean) |

## Check the proofs

[Install Elan](https://lean-lang.org/install/) if `lake` is not on your path. Then run this from the repository root:

```sh
lake build
```

Elan selects the Lean version pinned in `lean-toolchain`. The project does not require Mathlib. To inspect proof goals interactively, open the repository in VS Code with the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4).
