# When does a nested quantizer have to converge?

Keep both endpoints of the unit interval and add one new knot at each step. At budget `n` there are `n` gaps. For a uniformly distributed query, let `Eₙ` be its mean distance to the nearest knot and let `c = 1/(8 ln² 2)`. Ramshaw's 1978 theorem already gives the sharp lower bound `limsup nEₙ ≥ c`. The result here is a rigidity theorem, not a new value of that constant.

**If the cumulative excess `Σₖ≤ₙ (Eₖ − c/k)` stays below a fixed ceiling along even one unbounded subsequence of horizons, then `nEₙ → c` along the entire sequence.** Equivalently, failure of that limit forces the cumulative excess to tend to positive infinity, not merely to have occasional large values.

The proof gives a finite bound on how far splits can depart from the optimal scale. Each split into children `a,b` decreases `4E` by exactly `2ab`. Controlling the square roots of these decrements controls the cost remaining at every later budget.

[Illustrated paper](paper/rigidity.pdf) · [Editable TeX](paper/rigidity.tex) · [Integral theorem and contrapositive](Distortion.lean) · [Rigidity proof](Rigidity.lean) · [Finite-horizon estimate and logarithmic design](NestedQuantization.lean)

## Reproduce

From this directory with the pinned Lean toolchain:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.SpecialFunctions.Pow.Real
lake build
printf '%s\n' 'import Distortion' '#print axioms NestedQuantization.excess_escapes' | lake env lean --stdin
```

The package imports mathlib, not another research project. `Design` starts with one gap of length one. Each subsequent state must replace exactly one gap by two positive gaps of the same total length. Thus the formal theorem ranges over all choices of lengths and split locations. The formal integral is the sum over cells of the distance to their nearer endpoint. Formal index zero denotes the one-gap budget.

The classical design and limsup comparison are due to [de Bruijn and Erdős](https://www.renyi.hu/~p_erdos/1949-13.pdf) and [Ramshaw](https://doi.org/10.1016/1385-7258(78)90070-7); the binary entropy inequality is [Lin's Theorem 8](https://doi.org/10.1109/18.61115). The paper separates these ingredients from the cumulative penalty and rigidity result.
