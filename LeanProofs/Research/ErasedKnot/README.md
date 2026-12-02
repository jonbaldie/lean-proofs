# Can a sampling design tolerate losing one value?

Add sites to a circle without moving the old ones. At each budget an adversary erases one sample, and tells the decoder which site it erased. How accurately can the decoder recover a periodic 1-Lipschitz function in uniform norm?

Write `Eₙ` for the minimax error with `n` sites. Every nested design satisfies **limsup 2nEₙ ≥ 2.4939**. This improves the 1949 one-sided bound `1/log(3/2) ≈ 2.466303` for the same statistic. It is a lower bound, not the optimal constant.

For `n ≥ 2`, erasing a site joins its two incident gaps. The largest joined gap has length exactly `2Eₙ`. The proof tags nearly equal sibling gaps when a split creates them. When a later split destroys a tag, its surviving sibling constrains the length that can be split. Tracking this history beats the **sharp ceiling of 2.493621478…** for comparisons based on a fixed linear combination of single-gap and double-gap entropies and a uniform bound per insertion.

[Illustrated paper](paper/siblings.pdf) · [Editable TeX](paper/siblings.tex) · [Headline Lean theorem](ErasedKnot.lean) · [Sharp entropy ceiling](Sharp.lean) · [Scalar certificate in Lean](MarkedSiblingCertificate.lean)

## Verify

From this directory:

```sh
lake exe cache get Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean Mathlib/Analysis/Normed/Group/AddCircle.lean
lake build
python3 certificate.py
```

This is a separate Lake package so the other proofs do not acquire a mathlib dependency. The manifest pins mathlib; the Python checker uses only the standard library. Its 187 terminal triangles cover the entire continuous domain. Lean proves the same bound independently of Python, with no extra axioms. The root theorem `ErasedKnot.nested_erasure_lower_bound` takes only the site sequence and an injectivity proof. Index zero is the one-site prefix, so the displayed budget in Lean is `n + 1`.

## Prior work

See [de Bruijn and Erdős, §3](https://www.renyi.hu/~p_erdos/1949-13.pdf), [Bevan's two-gap ratio construction](https://arxiv.org/abs/2607.05330), and [Korsky's large-span one-sided bounds](https://arxiv.org/abs/2609.07196). The last paper cites an unpublished entropy argument for a ratio bound. No priority comparison with that unavailable text is asserted here. The method separation is mathematical: even if the two-entropy calculation was already known, no uniform one-insertion proof based on a fixed linear combination of those two entropies can yield the stated recovery bound.
