# How long must a universal erasing word be?

[Illustrated paper (PDF)](paper/universal-eraser.pdf) · [LaTeX source](paper/universal-eraser.tex)

## 1. Set the challenge and state the answer

Let $M(n)$ be the length of the shortest protected word that can reach every ternary word of length at most $n$, including the empty word. A protected word has no equal neighbors. A move deletes an adjacent pair `xx` or a consecutive triple `xyx` with $x\ne y$. Protection applies to the initial word. The same source must work for every target, but the moves may depend on the target.

| Target order $n$ | Minimum $M(n)$ |
| --- | --- |
| 0 | 0 |
| 2 | 13 |
| Odd $n\ge 1$ | $5n+4$ |
| Even $n\ge 4$ | $5n+5$ |

At every order, take the first $M(n)$ letters of `(ABABA CACAC BCBCB)∞`, ignoring spaces. The periodic construction reaches every target, and `exact_budget_iff` proves that a protected host exists within a given budget precisely when the budget is at least $M(n)$. [Upper bound](Periodic.lean) · [Exact minimum](Exact.lean)

Requiring only targets of length *exactly* $n$ gives the same minimum for $n\ge2$. At order one, `ABABCAC` reaches all three singletons at the minimum length of 7. Requiring the empty target as well raises the minimum to 9. If one asks for the entire descendant set to equal the targets of length at most $n$, the source itself rules this out for every positive $n$. Every host is longer than $n$ and reaches itself in zero moves. [Singleton cases](Finite.lean) · [Exact-length targets and descendants](Exact.lean)

## 2. Use hard targets from both ends

A reduction to a target preserves an ordered sequence of source letters. Every gap before, between, and after those survivors must erase. Conversely, erasing the gaps one at a time gives a reduction. For a nonempty target prefix, leave the final gap unchecked and record the earliest possible last survivor. All indices in the following argument start at zero. [Gap characterization](Gap.lean) · [Open endpoints](Lower.lean)

Choose each target letter to make this earliest endpoint as late as possible. The first can be forced to position 5 or later. Each subsequent choice advances at least five places. Write $p_f$ for the resulting endpoint after $f$ letters. Then $p_f\ge5f$. Reading the source backwards gives the corresponding bound $q_k\ge5k$. [Hard prefixes and reversal](Hard.lean)

Split a target into a hard prefix of length $f$, one middle letter, and a hard suffix of length $k$, with $f,k>0$ and $f+k+1=n$. Every choice of middle letter must fit both sides **at the same source position**. A protected gap of length 1, 2, or 4 cannot erase. If all three next letters fit by position $p+5$, the six letters beginning at $p$ must be `xyzyxt`, where $x,y,t$ are distinct and $z$ is either $x$ or $t$. This window and its reverse imply, for source length $L$,

$$
p_f+q_k+8\le L.
$$

If equality holds, some next letter forces an advance of at least six positions. If all three left extensions fit within five positions, the last letter of that window first fits at its fifth offset. The right-hand constraint forbids that position. The only later position still available carries a different letter by protection. [Six-letter windows and the separation lemma](Windows.lean)

Adding the two endpoint bounds gives $L\ge5n+3$ for $n\ge3$. At that length, the split with $f=1$ must attain equality. Its sixth-position advance makes the neighboring split with $f=2$ impossible when $n\ge4$. Thus $L\ge5n+4$. At $L=5n+4$ the two endpoints have at most one position of slack between them. If one uses that position before index $n-2$, equality forces a further position of slack at the next split. If the slack first occurs at $n-2$, reverse the source. Equality then forces slack at index two on the opposite side, which is already ruled out for $n\ge5$. Hence $p_f=5f$ for every $1\le f\le n-2$, in both directions. [Two-sided bound and equality](Separation.lean) · [Forced windows](AtThreshold.lean)

## 3. Pin down the four candidates at equality

For $n\ge5$, normalize the names of the three letters so that the source starts with `ABABAC`. Every length-three target must have an open embedding in the first 18 positions, and the same condition holds from the other end. Testing those triples together with the forced window constraints from step 2 leaves two possibilities for the first 16 letters at either end. In the interior, overlapping windows force each five-letter block to alternate between its first letter and the preceding block's first letter. The next block starts with the third letter. This determines the interior, which repeats every 15 letters. Three shared positions fix the alphabet names at the other end. [End tests](RigidityFront.lean) · [Interior and overlap](RigidityUnique.lean) · [Necessity](RigidityTemplates.lean)

Take the first $5n+4$ letters of either of these two words.

1. `(ABABA CACAC BCBCB)∞`
2. `ABABA CACAC (BABAB CBCBC ACACA)∞`

Each has a second ending. Replace its final 14 letters `(xyxyx)(txtxt)(ytyt)` with `(xyxyt)(xtxtx)(yxyx)`, using the same three distinct letters. These two choices of beginning and two choices of ending give the four templates. [Template definitions](Templates.lean)

## 4. Verify all four candidates at odd orders

All four are hosts for every odd $n\ge5$. At order 5 a finite check covers targets of lengths 4 and 5. At higher odd orders, a table records reachable source prefix lengths after the first four target letters. Each choice of the next letter carries one row into another. The ending check consumes the last two or three target letters and erases the remaining suffix. Any shorter target can be padded to length $n$ or $n-1$ with pairs `AA`, then reached by deleting those pairs. No alphabet permutation identifies different templates. Thus there are exactly four classes of shortest sources up to renaming, and 24 shortest words on the named alphabet. [Universality](OddTemplates.lean) · [Distinct orbits and trivial stabilizers](OddSlices.lean) · [Classification](Exact.lean)

## 5. Rule out all four candidates at even orders

For every even $n\ge6$, the two original templates miss the length-$n$ prefixes of `C(AABBCC)∞` and `C(CCBBAA)∞`, respectively. For each modified ending, replace the final target letter with its penultimate letter. To exclude every embedding, write $z=p-5k$, where $p$ counts the source letters consumed after retaining $k$ letters. In the interior the permitted offsets at most 7 alternate between `{1,5,7}` and `{-3,6}`. The proof allows all larger offsets and checks every transition back into this range. A final offset greater than 7 would lie beyond the source. At the original ending the only remaining offset is $-3$, leaving a seven-letter suffix that cannot erase. At the modified ending no offset remains. All four candidates of length $5n+4$ therefore fail. The periodic prefix of length $5n+5$ attains the next length. [Offset tables](EvenTable.lean) · [Missing targets](EvenTemplates.lean)

## 6. Check the remaining small orders

The empty word settles order 0. The singleton and pair bounds give 9 and 13. At orders 3 and 4 the structural bounds leave just lengths 18 and 24 to exclude. At each length the proof normalizes the first six letters and joins two protected halves. At order 4 every pair must also have an open embedding in the first 12 positions from either end. Each candidate that passes these filters has a certified missing target. This gives minima 19 and 25 even when only exact-length targets are required. [Orders 1 and 2](Finite.lean) · [Finite exclusions](Small.lean) · [Orders 3 and 4](Sharp.lean)

## Related work

The related per-target construction chooses a separate source for each word. Here a single protected source must realize every target within the budget. Ehrenfeucht, Haussler, and Rozenberg characterize iterated insertion by gaps generated from the empty word, including both end gaps. Reversing their insertion order gives our erasable-gap characterization for the insertion set `xx`, `xyx` with `x ≠ y`. Ordinary ternary subsequence universality has minimum $3n$, attained by repeating `ABC`. Here the gap constraints change the minimum and the shortest hosts. [Ehrenfeucht, Haussler, and Rozenberg, pp. 4–5](https://spl.cde.state.co.us/artemis/ucbserials/ucb51110internet/1982/ucb51110235internet.pdf) · [Ordinary subsequence universality](https://arxiv.org/abs/2007.09192) [Per-target construction](../ProtectedEraser/README.md) · [Day et al., *Subsequences with Gap Constraints*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2022.64)

## Verification

Run `lake build` from the repository root with the pinned Lean 4.36.0 toolchain. The root module imports the exact result. The local tables use kernel-checked proofs. A separate invocation of `leanchecker` for each of the 29 eraser modules replayed every module successfully. The quantified minimum and classification depend only on `propext`, `Classical.choice`, and `Quot.sound`. The following commands inspect the public results.

```sh
lake env lean --stdin <<'LEAN'
import LeanProofs
open LeanProofs.Research.UniversalEraser
#print axioms exact_budget_iff
#print axioms exact_length_budget_iff
#print axioms odd_minimizers_iff
#print axioms Odd.template_orbits
#print axioms even_template_misses
LEAN
```
