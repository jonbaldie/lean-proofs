# Exact reaching thresholds for two omitted states

[Illustrated paper (PDF)](paper/two-omissions.pdf) · [LaTeX source](paper/two-omissions.tex)

A binary deterministic automaton is *completely reachable* if every nonempty subset of its states is the image of the full state set under some word. Let $F_2(n)$ be the largest shortest-word length over all such automata on $n$ states and all targets omitting exactly two states.

For every $n\ge 3$, [`exactTwoOmissionThreshold`](Proof.lean) proves

$$
F_2(n)=
\begin{cases}
2n & n\text{ odd},\\
\max(2n,5n/2-3) & n\text{ even}.
\end{cases}
$$

The theorem takes two arbitrary transition functions on `Fin n`. Its upper bound produces a binary word whose image is exactly the requested target. Its lower bound gives a completely reachable automaton, a target, and a word attaining the bound, and quantifies over every word reaching that target. At eight states the maximum is 17. At nine it is 18.

## Numbered walkthrough

1. **Choose cycle coordinates.** A singleton omission must be reachable at every state. If both letters missed states, their final letters could account for at most two singleton omissions. If both were permutations, every image would be full. The permutation letter therefore rotates the omitted state of the singular letter through all $n$ positions. Label these positions from zero. In these coordinates $b(i)=i+1\pmod n$, and $a$ misses zero. Exactly two inputs $p,q$ map to one value $t$. Every other nonzero output has a unique input. Relabeling preserves exact word length. [Normalization proof](Normalization.lean)
2. **Try each orientation.** To omit $u,v$, take $d=v-u\pmod n$. If $d\ne t$, let $a(x)=d$. The word $ab^xab^u$ leaves first the hole $x$, then the holes $0,d$, and finally $u,v$. Its length is at most $2n$. Reversing the orientation succeeds unless $d=-d=t$. Distinct holes make that exception possible only for $n=2m$ and $t=m$. [Upper bound](Upper.lean)
3. **Reach the exceptional pair.** Immediately before $a$ produces holes $0,m$, the holes must be exactly $p,q$. These inputs cannot themselves be antipodal. Otherwise, removing the final singular letter and its trailing rotations from a shortest word for $p,q$ would give a shorter word for the same pair. Let $x,y$ be the unique preimages of $q-p,p-q$ modulo $n$. The labels $p,q,x,y$ are distinct. Their sum is at most $4n-10$, so one of $p+x,q+y$ is at most $2n-5$. The corresponding word reaches $p,q$ in at most $2n-3$ letters. One more $a$ and at most $m-1$ rotations give $5m-3$. [Separation argument](Bound.lean) and [orientation budgets](Upper.lean)
4. **Attain both branches.** In the Černý family, omitting the final two consecutive states costs at least $2n$. For $n=2m\ge8$, take $p=n-2$, $q=n-1$, $t=m$, $a(n-3)=1$, and $a(n-4)=n-1$. The explicit witness completes this table so that $a(b^{n-1}a)^2$ misses zero and doubles one. Rotations move this edge to each adjacent pair. Choose a missing state followed on the cycle by a present state. The corresponding word misses the former and has two inputs over the latter, so the preimage of the target is strictly larger than the target. Induction proves complete reachability. [Černý bound](Cerny.lean), [witness table](Witness.lean), and [complete-reachability proof](Complete.lean)
5. **Rule out shorter words.** In the even witness, reaching the holes $m-1,n-1$ costs at least $m$ letters after reaching $p,q$. The last singular letter on the way to $p,q$ must create either the holes $0,1$ or the holes $0,n-1$. The former needs a preceding hole at $n-3$ and at least $n-2$ trailing rotations. The latter needs a preceding hole at $n-4$ and at least $n-1$ trailing rotations. In each case every preceding hole has label at least the indicated one. Every singular letter omits zero, so reaching a nonempty set of holes with minimum label $j$ takes at least $j+1$ letters. Both orientations give the same lower bound $5m-3$. For $n=8$, the witness word $ab^5ab^6ab^3$ attains 17 and omits states 3 and 7. [Lower bound for arbitrary words](Lower.lean)
6. **Classify equality.** For $n=2m\ge8$, the only possible extremal target in cycle coordinates omits $m-1,n-1$, and the duplicate output must be $t=m$. With the oriented preimages $x,y$ from step 3, equality requires $p+x=q+y=2n-5$ as ordinary integers. This puts all four labels in the last four positions. A shorter route must reach some pair $r,s$, with $r\in\{x,y\}$ and $s\in\{p,q\}$, in at most $r$ letters. At most two letters can precede the last singular letter of that short route. Such a route exists exactly when $r-s\ge2$ and $a(0)=r-s$, or when $r-s=3$ and $a(1)=3$. The label and sum conditions, together with absence of these shortcuts for all four choices, are necessary and sufficient. [Equality classification](Equality.lean)

## Related work

Ferens and Szykuła give $5n/2$ for targets of size $n-2$ in Table 1. Their theorem applies to general alphabets. They discuss the gap to the binary lower bound immediately after the table. Their Example 2.4 also identifies the Černý family as attaining $n(n-|S|)$ in the worst case for each target size. [Theorem 5.7 and Table 1](https://arxiv.org/html/2208.05956#S6) and [Example 2.4](https://arxiv.org/html/2208.05956#S2.SS2)

Zhu gives an eight-state example requiring 17 letters. For even $n\ge10$, Example 14 and Lemmas 15–17 give a completely reachable family with a target requiring at least $5n/2-3$. The witness here shares the listed decisive transitions with Zhu's family, including $a(0)=n-3$, and uses the same last-singular-letter lower-bound argument. Its transition-table completion and certificate of complete reachability differ and work uniformly from $n=8$. The matching upper for every completely reachable binary automaton and the equality test are the contributions relative to these bounds. Historical priority remains open to independent review. [Zhu, Section 4](https://arxiv.org/html/2402.19089#S4)

Casas and Volkov give the defect-one and cycle coordinates in Section 2, including Lemma 1. Their subsequent standardization can replace a letter by a word. The length-preserving reduction here uses only the cycle coordinates and, when needed, a swap of letter names. Don's Proposition 15 already gives the $2n$ upper when the distance from the excluded state to the duplicated state is coprime to $n$. [Casas and Volkov's revised Theorem 1](https://arxiv.org/html/2311.00077v2#S1) covers standardized automata whose orbit subgroup is full. The odd-order theorem here does not require a full orbit subgroup or coprime distance. [Casas and Volkov, Section 2](https://arxiv.org/pdf/2205.09404#page=3) and [Don, Proposition 15](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i3p12/pdf/)

## Reproduce the checks

The repository pins Lean 4.36.0. Run from the project root.

```sh
lake build
lake env lean --stdin <<'LEAN'
import LeanProofs
#print axioms TwoOmissions.exactTwoOmissionThreshold
#print axioms TwoOmissions.extremalPair_iff
LEAN
```

Both declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
