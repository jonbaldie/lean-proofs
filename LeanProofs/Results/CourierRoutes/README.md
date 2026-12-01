# Courier routes

1. Start at `(0, 0)`. A leg adds `(2, 1)`, `(1, 2)`, or `(3, 0)`. All coordinates and leg counts are natural numbers.
2. `Reachable x y` says that some counts `a`, `b`, and `c` give `x = 2*a + b + 3*c` and `y = a + 2*b`. These counts describe a route because the legs can be taken in any order.
3. Each leg adds three to the sum of the coordinates. Therefore a reachable point has `(x + y) % 3 = 0`.
4. For a fixed `y`, replace any two `(2, 1)` legs with one `(1, 2)` leg. This keeps the vertical distance and saves three units horizontally. The shortest horizontal distance therefore uses `y / 2` legs of `(1, 2)`, rounded down, and only one `(2, 1)` leg if `y` is odd.
5. If `x + y` is divisible by three and `x` is at least that minimum, the leftover horizontal distance is a multiple of three. Take one `(3, 0)` leg for every three leftover units.
6. For example, `(4, 2)` is reachable with one `(1, 2)` leg and one `(3, 0)` leg. The point `(1, 5)` passes the divisibility check but is too far left to reach.

[Lean proof: `reachable_iff`](Proof.lean)

## Exact budgets under moving windows

After `i` legs, write the centered height as `hᵢ = yᵢ − i`. The three legs change it by `−1`, `0`, or `1`. A flat leg in these coordinates is the `(2, 1)` leg.

Fix the starting and ending heights and give an integer height interval at each time. First propagate the intervals in both time directions at unit speed. If the resulting lower and upper bounds cross, no route exists. Otherwise the minimum number of flats is the number of parity changes of `i + hᵢ` between consecutive forced heights. A greedy projection into the tightened windows gives the maximum. Every count of the correct parity between these bounds is possible.

[Paper (PDF)](paper/flat-leg-spectrum.pdf) · [LaTeX source](paper/flat-leg-spectrum.tex) · [Lean proof: `window_spectrum`](Windows.lean)

Run these checks from the repository root:

```sh
lake build LeanProofs.Results.CourierRoutes.Windows
python3 LeanProofs/Results/CourierRoutes/reproduce.py
```
