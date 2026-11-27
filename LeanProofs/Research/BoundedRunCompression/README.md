# Minimum number of capped signed doses

Each event changes one coordinate by a signed integer. Each coordinate has its own positive cap on the size of one event. Events may be ordered however we like. What is the shortest schedule that reaches a given vector from zero?

1. First look at one coordinate. If its target has magnitude `m` and its cap is `c`, any `k` events cover at most `k * c` in magnitude. Opposite signs can only cancel, so at least `m / c` rounded up events are necessary.
2. Use as many full doses of the target's sign as possible. Add one smaller dose if there is a remainder. This reaches the target in exactly the rounded-up number; `signed_optimal` proves both the construction and the lower bound.
3. Now filter any interleaved schedule by coordinate. Each filtered list is subject to the single-coordinate bound. The filtered lists partition the events, so their lower bounds add, regardless of how the original schedule was ordered.
4. Build an attaining schedule by concatenating the optimal single-coordinate schedules. Adding events at a different coordinate does not change the total at this one. `vector_budget_iff` proves that a budget suffices exactly when it is at least the sum of the rounded-up coordinate costs.
5. For instance, target `(-11, 5)` with caps `(4, 3)` needs five events: three for the first coordinate (`-4, -4, -3`) and two for the second (`3, 2`). Mixing those events does not change the result or reduce the minimum.
