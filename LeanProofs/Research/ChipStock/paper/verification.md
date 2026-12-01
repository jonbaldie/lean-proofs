# ChipStock verification

Run from the repository root. `lean-toolchain` pins `leanprover/lean4:v4.36.0`.

```sh
p=LeanProofs/Research/ChipStock/paper
q=.lake/paper-qa
mkdir -p "$q"
lean --version
lake build
lake build LeanProofs.Research.ChipStock.Spectrum LeanProofs.Research.ChipStock.Star
lake env lean "$p/check-axioms.lean"
python3 "$p/check-small.py"
tectonic --keep-logs --outdir "$q" "$p/stock-spectrum.tex"
pdftotext -layout "$q/stock-spectrum.pdf" "$q/stock-spectrum.txt"
pdftotext -layout "$p/stock-spectrum.pdf" "$q/bundled.txt"
cmp "$q/stock-spectrum.txt" "$q/bundled.txt"
pdftoppm -r 95 -png "$p/stock-spectrum.pdf" "$q/page"
```

The build includes the untouched modular compilation and forward dynamics. The signature and axiom report should list only Lean's usual axioms (`propext`, `Classical.choice`, `Quot.sound`) for the named theorems. The small-case check compares the offset test with direct enumeration of phase multisets and physically possible thresholds for all patterns at periods 1 through 8 and budgets 1 through `p + 1`. It checks 4,096 pattern/budget cases and reconstructs the stocks for 14,306 passing offsets. This is a cross-check, not the general proof. The bundled PDF has five pages. Inspect Figures 1, 2, and 3 on pages 2, 3, and 4. PDF bytes may differ on rebuilding due to metadata.

## Primary-source checkpoints

| Source inspected | Overlap and boundary |
| --- | --- |
| [Kriebel, version 1.0](https://aleckriebel.com/research/chip-firing-halting-simple-digraphs/paper.pdf), §3 Lemma 2 and §6 checkpoint argument | Gives exactly `p` counters by taking the finite difference of the target indicator; the same formula appears here at `d = p, r = 0`. The comparison claims the inverse criterion at other budgets, not the modular bank itself or Kriebel's simple-digraph reduction. |
| [Holroyd, Levine and Winkler, arXiv v2](https://arxiv.org/pdf/1511.00422v2), §4.1 Lemma 4.1 | Gives the parallel primed-toppler construction for a specified monotone unary output. Our input is a sign pattern, so the new step is deciding whether such an output exists at the prescribed budget with nonnegative initial hub stock. |
| [Farrell and Levine](https://lionellevine.github.io/coEulerian.pdf), §2.1 Lemma 2.1 and sink-last procedure | Supplies the established forward dynamical ideas. The checked first-crossing calculation is their specialization to stars. |
| [Alon and Segev](https://web.math.princeton.edu/~nalon/PDFS/staggering1.pdf), §1.1 | Uses shifted periodic inventory profiles, with a fixed population and a peak-minimization objective. It does not solve the inverse sign-pattern problem treated here. |

This comparison does not certify publication priority.
