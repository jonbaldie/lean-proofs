# Definition of Done

A research result is done when all four checks pass:

1. **Proof.** The Lean proof builds with `lake build` using the pinned toolchain. Check that the headline theorem states the result being claimed, with its hypotheses and quantifiers intact.
2. **Paper.** Bundle a publishable PhD-level research paper alongside the proofs. Include its editable source and rendered PDF, and link the PDF from the README. Write for a mathematically trained reader new to the problem: explain why it matters, state the theorem in plain language and precise terms, and walk through the proof. Use captioned diagrams to illustrate the critical steps. Distinguish the contribution from prior work and the checked result from its interpretation.
3. **Independent review.** An agent who did not author the work must check the proofs against the paper and read the rendered PDF, including its diagrams. Obtain an explicit `PASS` or `PASS+NOTES` on the release candidate. After a `FAIL`, fix the findings and repeat independent review until it passes.
4. **Publication.** Commit the reviewed proofs and paper to `main`, directly or by merge. Publish by direct push or PR merge, then fetch and verify that both `main` and `origin/main` contain the reviewed files. A local commit or an open PR is not publication.

Avoid: brittle references in `README.md` or other docs, such as “This contains 11 proofs...” Use stable descriptions and link to the research index instead of hard-coding a changing total.
