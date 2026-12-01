# How densely can codewords occur at restricted shifts?

[Illustrated paper (PDF)](paper/restricted-overlap.pdf) · [LaTeX source](paper/restricted-overlap.tex)

1. **Choose the distances.** Suppose a receiver reads a window of $n$ letters from an alphabet of size $q$. A code selects some of the $q^n$ possible windows. If $d$ is forbidden, two selected windows can never start $d$ places apart in the same stream. This includes two copies of the same word. Write $p$ for the largest fraction of words a code can select. The finite maximum is attained. [Word and occurrence definitions](Basic.lean) · [Maximum size](Maximum.lean)

2. **Find the target density on a line.** Mark positions in a repeating pattern so that no two marks are a forbidden distance apart. Let $u/v=\rho$ be the greatest fraction of marked positions, with $v$ the period of an optimal pattern. For a nonempty finite set $D$ of positive distances, put $b=\max D$. A graph can remember the last $b$ occupancy bits in $2^b$ states. Repeating a closed walk gives a legal pattern. Splitting a walk where it revisits a state gives shorter closed walks, and some simple cycle attains the best mean. Lean also gives an executable search through binary patterns of periods up to $2^b$. Lean optimizes over periodic packings. The cited distance-graph result also identifies this value with the independence ratio over arbitrary integer packings. [Cycle proof and finite search](Cycles.lean) · [Carraher et al., Theorem 1](https://arxiv.org/abs/1401.7183)

3. **The finite deficit has matching upper and lower bounds.** For $q\ge2$ and $n\ge128$, the theorem gives

   $$
   \frac{1}{v(n+1)}\ \le\ \rho-p\ \le\ \frac{(4b+2)\rho}{n}.
   $$

   Lean proves the equivalent integer inequalities for the attained code size. Both constants are independent of the alphabet size. For each fixed $D$, this gives exact order $1/n$. An optimal leading constant would be a stronger claim. When $D=[a,b]$ with $1\le a\le b$, every block of $a+b$ positions contains at most $a$ marks. Repeating $a$ marked positions followed by $b$ empty positions realizes $\rho=a/(a+b)$. [Sharp density theorem](Proof.lean) · [Interval formula](Interval.lean)

4. **Count windows on a circle.** On a circle of $N\ge n$ uniform letters, each length-$n$ window is uniform. Its selected starts form a legal periodic pattern. Counting all pairs of circles and selected starts gives $p\le\lfloor N\rho\rfloor/N$. With $u/v$ in lowest terms, one of the lengths $n\le N<n+v$ satisfies $Nu\equiv-1\pmod v$. Rounding then costs at least $(v-1)/(vN)$. The simpler bound in item 3 uses one of $n,n+1$ and works with an unreduced period. [Cyclic averaging and both rounding bounds](Upper.lean)

5. **Build a code close to the target.** Choose a length $k\le n$. A word has $m=n-k+1$ length-$k$ factors. Discard words with a repeated factor. Rank the factors and accept a word if its unique minimum lies away from both edges and at an allowed position of a translated packing. If two accepted words started at a forbidden distance, both minima would lie in their shared region. Each would have to be the minimum there, so they would occupy the same absolute position. Their allowed positions within the two windows would then differ by a forbidden distance. [Construction and proof of separation](Lower.lean)

   Averaging over translates and choosing a ranking for all words simultaneously gives a code of density at least

   $$
   \rho\,\frac{(m-2b)_+}{m}
   \left(1-\binom{m}{2}q^{-k}\right)_+,
   \qquad x_+=\max(x,0).
   $$

   For each pair of equal factors one can delete the later copy and recover it letter by letter, even when the copies overlap. Thus each of the $\binom{m}{2}$ pairs rules out at most $q^{n-k}$ words. Taking $k=\lfloor n/2\rfloor$ gives $n^3\le q^k$ for every $n\ge128$, and the edge and collision losses give item 3. The position-of-minimum selection rule occurs in the published parameterized syncmer construction. [Collision count](Collision.lean) · [Ranking argument](Ranking.lean) · [Finite rate](RateLower.lean) · [Dutta, Pellow and Shamir](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1010638)

6. **Identify the shift with arbitrary incoming letters.** Let the allowed signed shifts be $L-B,\ldots,L$, with $0\le L\le B$. A received word must determine which shift occurred. Each candidate explanation may use a different source word and different incoming letters. Every identifying code forbids starts at distances $1,\ldots,B$. Conversely, take a safe core of length $n-B$ and allow any $L$ letters on the left and $B-L$ on the right. The receiver always sees the whole core. Padding multiplies the number of words by $q^B$ and preserves its density. [Observation model, prefix/suffix equivalence and padding](Sync.lean)

   For $q\ge2$, $B\ge1$, and $n\ge B+128$, the largest identifying density $p_{\rm sync}$ satisfies

   $$
   \frac{1}{n+1}\ \le\ 1-(B+1)p_{\rm sync}\ \le\ \frac{4B+2}{n-B}.
   $$

   The one-sided limit is $1/(T+1)$ at $B=L=T$. The two-sided limit is $1/(2T+1)$ at $B=2T,L=T$. For fixed $T\ge1$ both deficits have order $1/n$. For growing $T=o(n)$ the displayed bound gives vanishing *relative* error. For one step in either direction, the code property already agrees with forbidding distances 1 and 2 at the original length for $n\ge2$. This resolves the $1/4$ to $1/3$ range in Theorem 4 at its upper endpoint. The source assumes $0\le t\le T<n$. It distinguishes opposite nonzero shifts even when their magnitudes agree. Remark 3 extends the binary model to $q$-ary alphabets. [Synchronization rate and one-step bound](Proof.lean) · [Ahlswede et al., Definitions 1–2, Theorems 3–4 and Remark 3](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/222.pdf)

7. **Read the published overlap lengths as start distances.** A suffix of one word agreeing with a prefix of another in $t$ letters gives start distance $n-t$. Quantifying over ordered pairs includes both orientations and equal words. The Lean equivalence sends the closed interval of overlap lengths $[t_1,t_2]$ to $[n-t_2,n-t_1]$. Ordinary proper overlaps require $1\le t<n$. The stream definition remains meaningful for larger start distances. With fixed $D$, every forbidden distance is a proper overlap once $n>b$. [Overlap parser and counterexamples](Counterexamples.lean)

   - **Stanovnik, Proposition 2.** Its hypotheses are $q\ge2$, $3\le n\le2t_2<2n$, and $1\le t_1\le t_2$. At $t_1=t_2=n-1$ its strict bound reads $p<1/(n+1)$. All binary words beginning with `01` have density $1/4$ and forbid shift one. Equality already contradicts strictness at $n=3$. In a string of length $2n-t_1$, a full window at offset $j(n-t_2)$ fits only for $0\le j\le\lfloor(n-t_1)/(n-t_2)\rfloor$. At the disputed specialization there are two possible starts. [Proposition 2 and its counting argument](https://link.springer.com/article/10.1007/s12190-025-02441-z)
   - **Blackburn et al., Section II, first upper bound.** The stated density bound is $1/(2n-2k+1)$ for forbidden overlap lengths $k,\ldots,n-1$. At $k=n-1$ it is $1/3$. The binary prefixes `0001, 0100, 0101, 0111, 1100, 1101` give density $3/8$ at length four and at every larger length by arbitrary suffix extension. Lean also recovers the printed inequality when $2k\le n+1$, exactly when the counting circle fits a full word. The paper places its $k\le n/2$ condition on the *second* theorem. [Theorems 1 and 2, arXiv version](https://arxiv.org/pdf/2211.10309) · [Accepted manuscript, Theorems II.1 and II.2](https://pure.royalholloway.ac.uk/files/56056236/Accepted_Manuscript.pdf)
   - **Padding has a purpose.** For $2\le L\le B<n$, the singleton binary word `100…0` forbids all starts at distances $1,\ldots,B$. Shifts of one and two can both expose only zeros. This gives a whole family where the unpadded converse fails. [Formal ambiguity witness](Counterexamples.lean)

8. **Prior results and scope.** The binary one-shift limit $1/2$ was already proved through the de Bruijn graph independence problem, and [Lichiardopol](https://www.sciencedirect.com/science/article/pii/S0012365X06000999) proves the corresponding limit for even alphabet sizes. In the synchronization model, Ahlswede et al. already attain the one-sided limiting bound at $T=2^m-1$ and discuss growing shifts $T=o(n/\log^2 n)$. Majer and Novaga also give a loop-sensitive length-four bound in the regime of growing alphabet size, with limiting density at least $91/240>1/3$. The present finite inequalities concern growing word length for general fixed shift sets. The source check establishes which published statements the examples contradict. Priority for the general rate and synchronization corollary remains unverified. [Ahlswede, Balkenhol and Khachatrian, Theorem 3](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/118.pdf) · [Majer and Novaga, Theorem 19](https://people.dm.unipi.it/novaga/papers/triglie/DeBruijn_final.pdf)

Run `lake build` from the repository root. The public entry points are `RestrictedOverlap.sharp_restricted_overlap`, `RestrictedOverlap.maximum_cycle_mean`, `RestrictedOverlap.sharp_synchronization`, and `RestrictedOverlap.bidirectional_one_density`. The development uses Lean 4.36 with its bundled standard library.
