# Lean Proofs

A collection of original proofs and counterexamples formalized in Lean 4.

From the `lean-proofs` directory, run `lake build` to check all proofs in the library. If you don't have `lake`, [install Elan](https://lean-lang.org/install/). Elan uses the Lean version pinned in `lean-toolchain`.

Start in [`LeanProofs/Basic.lean`](LeanProofs/Basic.lean). It proves `0 + n = n` for natural numbers by induction. Run `lake env lean LeanProofs/Basic.lean` to check just that file. To add a new proof file under `LeanProofs/`, import its module in `LeanProofs.lean` so `lake build` checks it.

[`LeanProofs/TripleMoves.lean`](LeanProofs/TripleMoves.lean) proves a reachability criterion for rows of integers. A move adds `t, -2t, t` to three consecutive entries. Two rows are connected by these moves exactly when they have the same length, sum, and position-weighted sum.

The counterexample `adjacent_transfer_counterexample` shows why checking only length and sum fails. Transferring a nonzero integer `t` from one entry to its right-hand neighbor keeps the sum fixed but changes the position-weighted sum by `t`. So no sequence of triple moves can perform that transfer.

For interactive proof goals, open this directory in VS Code with the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4). This starter uses Lean's built-in library and does not require Mathlib.