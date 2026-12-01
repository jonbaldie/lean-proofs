# Token bins

## Exact workload on a directed ring

A bin spends `pᵢ` tokens and sends `qᵢ` to its successor. Even if a firing creates tokens, every play terminates when the product `P` of the costs exceeds the product `Q` of the sends. Put `D = P - Q`. The longest play from `N` tokens then gains exactly `H` firings when `N` increases by `D` above an explicit cutoff. Here `H` is the largest length of a legal circuit that removes one `D`-token batch from its starting bin. The same circuit gives an exact exchange law at fixed total and identifies which bins can hold a full batch in a maximizing input.

[Illustrated paper (PDF)](paper/ring-workload.pdf) · [LaTeX source](paper/ring-workload.tex) · [Ring proof](Ring.lean)

Check with `lake build LeanProofs.Results.TokenBins.Ring LeanProofs.Results.TokenBins.Proof` from the repository root. Render with `tectonic LeanProofs/Results/TokenBins/paper/ring-workload.tex`.

## Original two-bin puzzle

1. Start with two bins containing natural numbers of tokens. A move exchanges two tokens from the left bin for one in the right, or three from the right for one in the left.
2. Each move reduces the total number of tokens. So no sequence of available moves can go on forever. A state where no move is available is called terminal.
3. A state is terminal exactly when the left bin has fewer than two tokens and the right has fewer than three. This gives six possible terminal states.
4. Every move preserves the residue of `left + 2 * right` modulo five. It also preserves whether the total is zero or positive. The theorems `step_invariants` and `invariants` establish these facts for one move and for a sequence of moves.
5. The six terminal states have distinct residues except for `(0, 0)` and `(1, 2)`. Both have residue zero, so residue alone cannot distinguish them. The first is empty and the second is positive. Together these two checks identify the terminal state, no matter which moves you chose.
6. For example, start at `(2, 3)`. Redeeming from the left first gives `(0, 4)`, then `(1, 1)`. Redeeming from the right first gives `(3, 0)`, then the same `(1, 1)`.

[Lean proofs: `unique_terminal_outcome` and `no_infinite_play`](Proof.lean)
