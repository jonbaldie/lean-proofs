# Verification: One order for two walls

| File | SHA-256 |
|---|---|
| [`box-geodesics.tex`](box-geodesics.tex) | `829abbeec99cd3836482f7dd4a5a93e465db756b38f75ed05c62142c4bb07335` |
| [`box-geodesics.pdf`](box-geodesics.pdf) | `73ebe0b585b0f41f80078e0d07cbfbc536c98278b6559dfcbc65c456d6d6ee09` |

The PDF is eight pages (91,057 bytes). The diagrams on pages 4 and 5 show an actual tie prefix that breaks the upper wall and a cut vertex repaired by changing one margin.

From the repository root:

```sh
D=LeanProofs/Results/TripleMoveReachability
lake build +LeanProofs.TripleMoves
lake env lean "$D/paper/Check.lean"
(cd "$D/paper" && PYTHONDONTWRITEBYTECODE=1 python3 reproduce.py)
(cd "$D/paper" && SOURCE_DATE_EPOCH=0 tectonic --only-cached box-geodesics.tex)
shasum -a 256 "$D/paper/box-geodesics.tex" "$D/paper/box-geodesics.pdf"
```

- **Lean 4.36.0:** a clean build of just the named target and its dependencies succeeded (37 jobs). [Check.lean](Check.lean) loads the exported milestone, not a mock graph. Both [graph equivalences](../GraphBox.lean) report only `propext`, `Classical.choice`, `Quot.sound`; the original reachability, one-floor, padded-path, and locked-site results remain available. The original [`Proof.lean`](../Proof.lean) is unchanged (Git blob `91dd2d7c1bea61c5b1ec74d48e147c0106d8b33e`).
- **Replay, CPython 3.9.6:** [reproduce.py](reproduce.py) tested 1,942 grounded graph/margin instances against independent row-prefix permutation search: 1,624 accepted, 318 rejected. It replayed 314,992 signed paths in the minimal padded box; script recovery, domain guards, the mixed-sign tie and clique obstructions/repairs passed. This checks the reference Python implementation, not the truth of the unbounded theorem.
- **Paper, Tectonic 0.17.0:** two cached renders under `SOURCE_DATE_EPOCH=0` gave byte-identical PDFs and no TeX warnings. Use the same tool and cached bundle for hash comparison (`--only-cached` requires a populated cache).
- **Scope:** [GraphBox.lean](../GraphBox.lean) checks necessity and sufficiency for every qualifying integer box and signed script on every grounded finite simple graph in the stated regime. The classical `st`-numbering/biconnectivity reduction, the polynomial recognition implementation and heap costs, the short-row no-padding refinement, and literature comparisons are separate mathematical or computational claims. No priority claim or characterization below the margin regime is made. No repository-wide build or publication is part of this check.
