# When does a directed star reach a terminal stock?

[Illustrated paper (PDF)](../paper/stock-spectrum.pdf) · [LaTeX source](../paper/stock-spectrum.tex) · [ChipStock synthesis](../README.md)

A hub has one outgoing arc to each of its $d$ leaves. Leaf $i$ has $p_i>0$ return arcs to the hub and starts with $0\le q_i<p_i$ chips. A vertex can fire when it has at least its outdegree in chips. It sends one chip along each outgoing arc. A terminal word is a finite sequence of legal firings that ends with every vertex below its firing threshold.

Choose a natural threshold $K$ and an initial hub stock $h\ge 0$ satisfying $h+\sum_i q_i=d+K-1$. Define the sum of leaf residues by

$$
S(t)=\sum_i ((q_i+t)\bmod p_i).
$$

A terminal word exists exactly when $S(t)\ge K$ for some $0\le t<\operatorname{lcm}_i p_i$. Every terminal word fires the hub exactly as many times as the least such $t$. The initial state itself is terminal if $S(0)\ge K$. The Lean statements are in [Proof.lean](Proof.lean).

## Why the first crossing determines the count

Start with all leaves below threshold. After each legal hub firing, fire every leaf that has reached its threshold. Each leaf has gained one chip, so it can fire at most once in this round. Its new stock is its previous stock plus one modulo its period. After $t$ rounds the leaves therefore hold $S(t)$ chips. Conservation puts $d+K-1-S(t)$ chips at the hub, enough for another firing exactly when $S(t)<K$. This constructs a legal terminal word at the first crossing. [Model.lean](Model.lean) and [Round.lean](Round.lean)

Now take any legal terminal word with $m$ hub firings. If there were no crossing through time $m$, the round construction could legally fire the hub $m+1$ times. Least action bounds every legal word's hub count by $m$, so a first crossing must occur. The constructed terminal word and the given one have the same firing counts by least action in both directions. Finally, every leaf period divides their lcm, so reducing time modulo that lcm preserves the profile. [Least action](../../NetworkLeastAction/Proof.lean) and [first-crossing proof](Proof.lean)

For example, take leaf periods 2 and 3, both phases zero, and four chips at the hub. The threshold is 3. Across the six times in one period the residue sums are 0, 2, 2, 1, 1, and 3. Every terminal word fires the hub five times. With five initial hub chips the threshold is 4, and no terminal word exists.

**Scope.** This is the forward test for a given star. It needs positive return multiplicities and reduced initial phases, but does not require a common period. The proof specializes Farrell and Levine's [sink-last schedule and least action](https://lionellevine.github.io/coEulerian.pdf). The paper treats the distinct inverse problem of which exact budgets realize a prescribed candidate crossing set when all leaf periods are equal. The forward theorem turns that set into a claim about the first crossing only; it does not make later candidate checkpoints reachable.

Check the development with `lake build LeanProofs.Research.ChipStock.Dynamics.Proof` from the project root.
