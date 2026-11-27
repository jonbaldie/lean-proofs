# Robust window capacity

Lay out a row of flags whose length is a multiple of the window width `w`. After a window is chosen, someone may turn on up to `e` more flags inside it. How many flags can the original row contain if no full window may end up with more than `r + e` flags? Assume `r + e < w`; otherwise every row is safe.

1. When `r + e < w`, a full window is safe exactly when it starts with at most `r` flags. One direction follows by adding the two limits. In the other direction, turn on as many flags as possible, up to `e`. If the attacker runs out of space, the window is full and still exceeds the limit. `robust_iff` checks both cases.
2. Split a row of length `k * w` into `k` blocks of width `w`. Each block is itself a full window, so the whole row can contain at most `r * k` flags.
3. Build a block with `r` flags on and the rest off. Repeat it `k` times. Any window starting partway through a block contains the end of that block and just enough of the next block to make up the missing beginning. As a result, it has exactly the same count as a whole block.
4. `periodic_window_flags` checks the crossing windows. `exact_capacity` uses this construction to attain the bound, including the empty row when `k = 0`.
5. For example, with `w = 5`, `r = 2` and `e = 1`, repeat `11000` three times. Every full window contains two original flags, so at most three are on after an edit. The row attains the bound of six flags.

For the broader coding-theory context, see Nguyen, Cai and Immink, [*Efficient Design of Subblock Energy-Constrained Codes and Sliding Window-Constrained Codes*](https://arxiv.org/abs/2009.09558).
