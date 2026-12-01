# Least action for additive networks

Let `V` be any type with decidable equality. A stock assigns an integer to each vertex. Firing `v` adds `e v u` to the stock at `u`. The only sign assumption is `0 ≤ e v u` when `v ≠ u`. The diagonal effect can have either sign. A legal word fires a vertex only when its activation predicate holds at that vertex's current stock. Each activation predicate must be monotone in that stock. A stable state has no active vertex.

`least_action` says that every legal word uses each vertex at most as often as any word whose final state is stable. The stable word need not be legal. `least_action_threshold_gate` specializes this result to a threshold and a separate monotone gate on the same stock. The gate can also encode a fixed permission for each vertex.

## Derivation

1. Additive effects commute. Consequently, `run_perm` proves that permuting a word does not change its final stock.
2. If a word omits vertex `v`, every firing in that word has a nonnegative effect at `v`. Thus `absent_nondecreasing` shows that the word cannot lower the stock at `v`.
3. Take the first vertex `v` of a nonempty legal word. If a proposed stable word omitted `v`, step 2 and monotonicity would leave `v` active at the proposed final state. That contradicts stability.
4. The stable word therefore contains `v`. Move one occurrence to its front using `List.perm_cons_erase`. Both words now start with the same firing, and the remaining proposed word still reaches the same stable state from the new stock.
5. Apply induction to the legal tail and the erased stable word. Add back the common occurrence of `v`. This gives the count inequality at every vertex.
6. Apply the inequality in both directions to two legal terminal words. Their counts agree, so `terminal_perm` makes them permutations. Step 1 then gives `terminal_state_unique`.

## Firing history

7. A site may now have a different threshold for its first firing, second firing, and so on. It may also wait for other sites to reach specified firing counts. The prerequisites based on the full history must stay true as counts increase, but the threshold for the site's own firing number need not be monotone.
8. If the proposed stable word omits the first site, its own firing number has not changed. Its stock and all public counts can only increase. The site therefore remains eligible, again contradicting stability.
9. Stock and count updates both commute, so removing the common first firing still works. `history_least_action` proves the count bound for these time-varying rules.

## Why cross-stock gates need more assumptions

An arbitrary monotone predicate on the whole stock does not satisfy the conclusion. The checked `CrossStockCounterexample` uses two vertices, `false` and `true`, each initially holding one unit. Firing a vertex subtracts one unit from its own stock and changes no other stock. Vertex `false` is active when both stocks are at least one. Vertex `true` is active when its own stock is at least one. Both activation predicates are monotone in the entire stock function.

The one-letter word `[false]` is legal. The word `[true]` ends in a stable state because it disables both vertices, yet it contains no `false` firing. The example therefore violates the proposed count inequality. A prerequisite on another stock can become false when that other vertex fires, even though all off-diagonal effects are nonnegative. Additional restrictions on such prerequisites would be needed for a cross-stock theorem.

## Checking a terminal word with one cross-stock guard

Suppose the supplied terminal word omits one designated probe and every other site has a monotone local guard. The word bounds all legal firing counts exactly when there is no legal prefix that enables the probe without firing it. A conjunction of coordinate lower bounds can be checked in polynomial time in the explicit word length and input size. Saturate the ordinary actions under a count cap, then cut the cap at any tested stock that falls short. When there is an enabling prefix, the search finds its greatest possible firing count vector. [Conjunctive proof](Conjunctive.lean)

Positive CNF with two tests per clause makes the decision problem coNP-complete. For each input CNF, `terminal_budget_reduction` constructs a legal stable word that omits the probe and bounds all legal words exactly when the input is unsatisfiable. The proof checks the reduction, not the polynomial cost model or the completeness of 3-SAT. [Reduction proof](WidthTwo.lean)

Read the [paper (PDF)](paper/guard-width.pdf) or [LaTeX source](paper/guard-width.tex) for the exact promises, algorithm, examples, and comparison with earlier work on predicate detection, chip firing, and Petri nets. The local least-action baseline is established theory; see Bond and Levine, [*Abelian networks I. Foundations and examples*](https://arxiv.org/abs/1309.3445).

## Check

From the project root, run `lake build LeanProofs.Research.NetworkLeastAction.Conjunctive LeanProofs.Research.NetworkLeastAction.WidthTwo`. Both targets import the original `Proof.lean` through `CrossStock.lean`.
