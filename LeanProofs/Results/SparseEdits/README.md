# Three invisible sparse edits

1. Choose integer positions `i < j < k`. At those positions make corrections `x, y, z`, each chosen from `-2, -1, 1, 2`. The corrections are invisible to the plain total when `x+y+z = 0`, and to the position-weighted total when `i*x+j*y+k*z = 0`.
2. The plain total can vanish only if the corrections are a permutation of `1, -2, 1` or a permutation of `-1, 2, -1`. The correction with magnitude two is the exceptional correction.
3. If the exceptional correction is at the first or last position, the weighted equation would make that extreme position the average of the other two. Strict ordering rules that out.
4. The exceptional correction must therefore be at `j`. The weighted equation becomes `i+k = 2*j`, so the positions are evenly spaced. Conversely, evenly spaced positions and either correction pattern make both totals vanish. The theorem `invisible_iff` proves both directions.
5. For example, positions `0, 1, 2` with corrections `1, -2, 1` have plain total `1-2+1 = 0` and weighted total `0-2+2 = 0`. The theorem `example_invisible` checks this example.

[Lean proof: `invisible_iff`](Proof.lean)
