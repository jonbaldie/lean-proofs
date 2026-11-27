# Eraser fork

1. A word uses the three letters A, B and C. A move deletes two adjacent copies of a letter, or deletes a block ABA where A and B differ. The prefix and suffix in `Step` allow a deletion anywhere in the word.
2. For each letter X, choose a different letter Y and replace X with `YYXYY`. Delete the two `YY` pairs to retain X. Alternatively, delete the middle `YXY` and then the remaining `YY` to erase the whole block.
3. Apply this replacement to every letter in a target word. Each local deletion can happen without touching the other blocks. So the expanded word can shrink to the target, or you can erase it entirely.
4. Choose `ABC` repeated `n` times as the target. Each letter differs from the next letter and from the letter two places ahead. The rolling predicate `Good` records these local facts. They rule out both permitted deletion patterns at every position, so the repeated word is irreducible.
5. The theorem `unbounded_fork` proves that, for every natural number n, one input has both outcomes and the irreducible outcome has length `3*n`.
6. For n = 1, the input is the concatenation of the three replacement blocks for A, B and C. It reduces to either the empty word or `ABC`. No move is available in `ABC`.

[Lean proofs: `arbitrary_target_fork` and `unbounded_fork`](Proof.lean)
