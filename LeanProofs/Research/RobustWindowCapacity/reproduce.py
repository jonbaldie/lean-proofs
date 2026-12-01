from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def brute(w, r, k):
    n = k * w
    out = Counter()
    for bits in product((0, 1), repeat=n):
        tail = bits + bits[:w-1]
        if all(sum(tail[i:i+w]) <= r for i in range(n)):
            out[r*k - sum(bits)] += 1
    return out


def states(w, r):
    return [a for a in product((0, 1), repeat=w) if sum(a) <= r]


def block_edges(w, r):
    blocks = states(w, r)
    edges = {a: [] for a in blocks}
    for a in blocks:
        for b in blocks:
            slack = [r - sum(a[i:] + b[:i]) for i in range(w)]
            if min(slack) >= 0:
                edges[a].append((b, sum(slack)))
    return edges


def hop_edges(w, r):
    edges = {a: [] for a in states(w, r) if sum(a) == r}
    for a in edges:
        for i in range(w):
            j = (i+1) % w
            if a[i] == 1 and a[j] == 0:
                b = list(a)
                b[i], b[j] = 0, 1
                edges[a].append((tuple(b), 0))
    return edges


def projected_edges(edges, r):
    return {a: Counter(c for b, d in edges[a] if d == 0
                       for c, e in edges[b] if e == 1 and sum(c) == r)
            for a in edges if sum(a) == r}


def trace(edges, n, limit):
    out = Counter()
    for a in edges:
        paths = {(a, 0): 1}
        for _ in range(n):
            nxt = defaultdict(int)
            for (s, cost), count in paths.items():
                for t, d in edges[s]:
                    if cost + d <= limit:
                        nxt[t, cost+d] += count
            paths = nxt
        for (t, cost), count in paths.items():
            if t == a:
                out[cost] += count
    return out


def differences(xs):
    return [b-a for a, b in zip(xs, xs[1:])]


@cache
def primitive_sum(w, e):
    # Partition the full sum over w-th roots by the order of the root.
    return (w if e % w == 0 else 0) - sum(
        primitive_sum(m, e) for m in range(1, w) if w % m == 0
    )


def spectral_trace(w, r, d):
    totals = [0] * w
    for subset in combinations(range(w), r):
        coeffs = [1] + [0] * (w-1)
        for _ in range(w*d):
            coeffs = [sum(coeffs[(e-j) % w] for j in subset) for e in range(w)]
        totals = [a+b for a, b in zip(totals, coeffs)]
    # Average over primitive roots, then include the common shift to twisted roots.
    num = (-1)**((r-1)*d) * sum(n * primitive_sum(w, e) for e, n in enumerate(totals))
    den = primitive_sum(w, 0)
    assert num % den == 0
    return num // den


def main():
    for w in range(2, 7):
        for r in range(1, w):
            block = block_edges(w, r)
            hop = hop_edges(w, r)
            assert projected_edges(block, r) == {a: Counter(b for b, _ in es)
                                                  for a, es in hop.items()}, (w, r)
            for k in range(1, 17//w + 1):
                raw = trace(block, k, w*r*k)
                assert all(cost % w == 0 for cost in raw), (w, r, k)
                assert Counter({cost//w: n for cost, n in raw.items()}) == brute(w, r, k), (w, r, k)
            descents = sum(sum(a > b for a, b in zip(p, p[1:])) == r-1
                           for p in permutations(range(w-1)))
            assert trace(hop, w, 0)[0] == w * descents, (w, r)
    print('PASS: rooted word counts (n <= 17), projected edges, and the one-deficit Eulerian formula')

    cases = [(2, 1, 1), (2, 1, 2), (3, 1, 1), (3, 2, 2), (4, 2, 1),
             (4, 2, 2), (5, 2, 1), (5, 3, 1), (6, 3, 1)]
    for w, r, d in cases:
        L = w*d
        block = block_edges(w, r)
        counts = [trace(block, k, L)[L] for k in range(L+1, 2*L+5)]
        if (w, r, d) == (4, 2, 1):
            assert counts[:5] == [700, 1344, 2352, 3840, 5940]
        if r == 1:
            for k, count in enumerate(counts, start=L+1):
                m = k-d
                assert count*m == k*w*comb(L + m - 1, L)
        for _ in range(L):
            counts = differences(counts)
        walks = trace(hop_edges(w, r), L, 0)[0]
        assert walks > 0 and counts == [walks]*len(counts), (w, r, d, counts, walks)
        assert walks == spectral_trace(w, r, d), (w, r, d, walks)
        print(f'PASS: w={w} r={r} D={d}: difference order {L} = hop trace = spectral sum = {walks}')


if __name__ == '__main__':
    main()
