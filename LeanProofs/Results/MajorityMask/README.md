# Majority mask

1. A row is a list of Boolean flags. The detector examines each consecutive triple without wrapping around the ends. It outputs true when at least two flags in the triple are true.
2. `detector_false_iff` proves that the detector outputs false exactly when the triple contains at most one true flag. `quiet` applies that condition to every consecutive triple. Rows shorter than three have no windows.
3. `bound_of_length` proves that a quiet row of length `3*n` contains at most `n` true flags. The proof removes three flags at a time. The first triple contributes at most one, and the remaining row is still quiet.
4. `encode` places each payload flag before two false fillers. For example, `[true, false, true]` becomes `[true, false, false, false, false, false, true, false, false]`.
5. `encode_length` and `encode_quiet` prove that every encoded payload has length three times the payload length and every window outputs false. `encode_injective` proves that distinct payloads give distinct rows. Thus the `2^n` payloads of length `n` give `2^n` distinct quiet rows of length `3*n`.
6. Choose a payload with every flag true. Its encoded row has exactly `n` true flags and still returns false in every window. That reaches the upper bound.

[Lean proofs: `bound_of_length`, `encode_quiet`, `encode_injective`, and `all_true_attains`](Proof.lean)

## Error-correcting codes at maximum weight

[Research paper (PDF)](paper/saturated-majority-codes.pdf) · [LaTeX source](paper/saturated-majority-codes.tex)

A quiet row of length `3*n` and weight `n` is determined by two breakpoints. Its Hamming distance from another such row is twice their Lee distance after subtracting an explicit gap correction. [The distance formula](Distances.lean) shows why a planar Lee code need not be a valid binary Hamming code near the diagonal.

For minimum Hamming distance `2*d`, [`maximum_packing`](Packing.lean) proves two-sided finite bounds with leading term `n² / (d² + (d mod 2))` when `d = o(n)`. The lower bound comes from an explicit coloring after removing a strip of width `floor(d/2)`. [`unsafe_strip_iff`](Packing.lean) characterizes exactly which strip widths fail to preserve separation.

[`four_iff`](HighDistance.lean) proves that four codewords exist exactly when `3*d ≤ 2*n`, for positive `d`. If `2*n < 3*d` and `d ≤ n`, the maximum is exactly three.

Verify the Lean modules with `lake build LeanProofs.Results.MajorityMask.HighDistance`.
