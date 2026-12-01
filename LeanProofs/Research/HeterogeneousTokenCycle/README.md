# Heterogeneous two-bin token cycle

This result covers two bins with arbitrary natural-number radices `p, q ≥ 2`. A state `(a, b)` contains `a` tokens in the first bin and `b` in the second. A first-bin redemption replaces `p` tokens with one token in the second bin. A second-bin redemption replaces `q` tokens with one token in the first bin. The Lean development proves termination and a complete classification of common terminal states for any two starting states. It does not claim the general ring result.

## Counting firing schedules

[Counting firing schedules at the boundary of a two-bin cycle (PDF)](paper/schedule-counts.pdf) · [LaTeX source](paper/schedule-counts.tex)

The paper counts legal firing orders from `(0, b + q*a + (p*q - 1)*n)` to a fixed stable target `(a,b)`. It shows that, for a nonempty target, a positive fraction of the paths allowed by the first wall also respect the second wall as `n` grows. First exits give that fraction and its `1/n` correction. For `p = 2`, `q = 3`, and `(a,b) = (1,1)`, the limiting fraction lies in `(0.63119273112762, 0.63119273112764)`.

Lean checks the duplicate-free enumeration of legal firing words, the recursive first-exit partition, and the integer bounds used in the geometric majorant. The paper proves the grouped first-exit identity, the ballot evaluation, and the asymptotics separately.

```sh
lake build +LeanProofs.Research.HeterogeneousTokenCycle.FirstExit
python3 LeanProofs/Research/HeterogeneousTokenCycle/reproduce.py
tectonic LeanProofs/Research/HeterogeneousTokenCycle/paper/schedule-counts.tex
```

## Terminal-state derivation

1. Each redemption reduces `a + b` by at least one. Strong induction on that sum gives a finite sequence of redemptions ending at a state with `a < p` and `b < q`. The theorem `stable_iff_no_step` proves that these inequalities characterize states with no available redemption.
2. Give the bins weights `1` and `p`, so a state has weight `W = a + p*b`. A first-bin redemption preserves `W`. A second-bin redemption reduces `W` by `M = p*q - 1`. Thus the ordinary residue of `W` modulo `M` is invariant.
3. Each redemption produces at least one token. Consequently a positive starting state cannot reach the empty state. This distinction matters because both `(0, 0)` and the stable state `(p-1, q-1)` have weight congruent to zero modulo `M`.
4. Define the key to be zero when `W = 0`, and otherwise `1 + ((W - 1) % M)`. For positive weights this is the representative of the residue in `1` through `M`. Every redemption preserves the key, including a wrap from the second bin to the first.
5. At a stable state, `W ≤ M`. Its key therefore equals its weight. Stable states with equal weights are equal: the first coordinate lies below `p`, so it determines the remainder, and the second coordinate determines the quotient.
6. Every start reaches a stable state, and its key determines that state. The theorem `terminal_unique` proves that any two terminal states reachable from one start are equal. The stronger theorem `classification` proves that two starts have a common reachable terminal state if and only if their keys agree. This includes both the residue condition and the distinction between empty and positive starts.

## Example

Take `p = 3`, `q = 4`, and start at `(8, 3)`. Its weight is `17`, and `M = 11`. The key is `6`. One legal sequence is `(8, 3)`, `(5, 4)`, `(2, 5)`, `(3, 1)`, `(0, 2)`. The last state is stable and has weight `6`. Lean checks this sequence in the example at the end of `Proof.lean`. Any other legal sequence that reaches a stable state has the same endpoint.

The exchanges can be modeled as directed chip-firing: send one token to the other bin and the rest to a sink. For the broader theory, see Holroyd et al., [*Chip-Firing and Rotor-Routing on Directed Graphs*](https://arxiv.org/abs/0801.3306).

Check the development with `lake env lean LeanProofs/Research/HeterogeneousTokenCycle/Proof.lean` from the repository root. The file imports Lean core and uses no additional axioms or proof placeholders.
