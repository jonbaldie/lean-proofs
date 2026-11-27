# Causal second difference and finite support

Let `r : Nat → Int` be any residual. Define `S(n)` as the sum of `r(k)` for `k < n`, and define `M(n)` as the sum of `k * r(k)` over the same range. In the Lean file these are `partialSum r n` and `moment r n`.

1. Set `x(n)` to the sum of `S(i)` for `i < n`. The empty sums give `x(0) = x(1) = 0`.
2. Adding one term gives `x(n+1) - x(n) = S(n)`. Since `S(n+1) - S(n) = r(n)`, the second difference of `x` at `n` is `r(n)`.
3. Any other sequence with the same two initial values and second differences agrees with `x`. Induction determines each new entry from the previous two. Thus the inverse exists and is unique.
4. Induction on `n` gives `x(n+1) = n * S(n) - M(n)`. The first difference at the same point is `S(n)`.
5. Suppose `r(k) = 0` for every `k >= n`. Then `S(n+j) = S(n)` for every `j`, and summing the constant first difference gives `x(n+j) = x(n) + j * S(n)`.
6. If `x` vanishes from `n` onward, its values at `n` and `n+1` force `S(n) = 0`. The closed formula then forces `M(n) = 0`. Conversely, if both moments vanish, the formula gives `x(n+1) = 0`, the first difference gives `x(n) = 0`, and the linear tail vanishes. This includes `n = 0`.

For example, take `r(0) = 1`, `r(1) = -2`, `r(2) = 1`, and `r(k) = 0` for `k >= 3`. At `n = 3`, both moments vanish. The constructed sequence begins `0, 0, 1, 0, 0` and is zero from index 3 onward.

Check the proofs with `lake env lean LeanProofs/Research/CausalFiniteInverse/Proof.lean` from the repository root.

## Minimum length of a signed-dose schedule

7. An event `(i, a)` adds the integer dose `a` at coordinate `i < n`, with magnitude at most the positive cap `caps i`. Filtering an interleaved schedule at `i` and summing its doses gives `extract s i`. To reach a total of magnitude `m`, the signed-dose bound requires at least `m / caps i` events rounded up, even when some doses cancel.
8. The events with coordinate below `i+1` split into the events below `i` and the events at `i`. Adding the coordinate bounds therefore gives a lower bound on the full schedule length. For the required inverse sequence this sum is `need r caps n`.
9. To attain the bound, visit each coordinate in order. Use full doses of the required sign and one final dose if there is a remainder. Concatenating these groups realizes the inverse below `n` in exactly `need r caps n` events. Every coordinate from `n` onward receives zero.
10. The initial values and second differences force every realizing schedule to give the unique inverse. When the residual vanishes from `n` onward, that inverse has the required zero tail exactly when both moments vanish. Thus `schedule_budget_iff` says that a schedule of length at most `B` exists exactly when both moments vanish and `need r caps n ≤ B`.

Build the schedule theorem and its dependencies with `lake build +LeanProofs.Research.CausalFiniteInverse.Schedule`.
