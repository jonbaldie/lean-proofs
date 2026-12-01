"""Exhaustive small-instance replay; run with python3 (not -O). No dependencies."""
from itertools import combinations, permutations, product
from box_paths import common_order, recover_script, schedule


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for i, (v, w) in enumerate(pairs):
            if mask >> i & 1:
                adj[v].add(w)
                adj[w].add(v)
        yield adj


def ground(adj, active):
    remaining = set(active)
    while remaining:
        new = {v for v in remaining if adj[v] <= remaining}
        if remaining == new:
            return False
        remaining = new
    return True


def check_path(adj, c, lo, hi, moves):
    # Oracle uses row coordinates; no reference order, tie, or st-numbering test.
    y = [sum(c[w] - c[v] for w in ns) for v, ns in enumerate(adj)]
    low = [min(0, z)-p for z, p in zip(y, lo)]
    high = [max(0, z)+p for z, p in zip(y, hi)]
    row = [0]*len(c)
    steps = 0
    for v, s in moves:
        assert abs(s) == 1
        row[v] -= len(adj[v])*s
        for w in adj[v]:
            row[w] += s
        if not all(l <= z <= h for l, z, h in zip(low, row, high)):
            return False
        steps += 1
    return row == y and steps == sum(map(abs, c))


def main():
    if not __debug__:
        raise ValueError('assertions must be enabled')
    instances = accepted = paths = 0
    for n in range(5):
        for adj in graphs(n):
            for mask in range(1 << n):
                a = [v for v in range(n) if mask >> v & 1]
                if not ground(adj, a):
                    continue
                active = set(a)
                critical = [v for v in a if adj[v] <= active]
                base = [len(ns)-1 if v in active else len(ns & active)//2
                        for v, ns in enumerate(adj)]
                for bits in product(range(4), repeat=len(critical)):
                    lo, hi = base[:], base[:]
                    for v, bit in zip(critical, bits):
                        lo[v] += bit & 1
                        hi[v] += bit >> 1
                    order = common_order(adj, active, lo, hi)
                    ones = [int(v in active) for v in range(n)]
                    exists = any(check_path(adj, ones, lo, hi, ((v, 1) for v in p))
                                 for p in permutations(a))
                    assert exists == (order is not None), (adj, a, lo, hi)
                    instances += 1
                    if order is None:
                        continue
                    accepted += 1
                    probe = [v+2 if v in active else 0 for v in range(n)]
                    x = [1-v for v in range(n)]
                    y = [x[v]+sum(probe[w]-probe[v] for w in ns) for v, ns in enumerate(adj)]
                    assert recover_script(adj, order, x, y) == probe
                    for values in product(range(-3, 4), repeat=len(a)):
                        c = [0]*n
                        for v, z in zip(a, values):
                            c[v] = z
                        moves = ((v, s) for _, v, s in schedule(order, c))
                        assert check_path(adj, c, lo, hi, moves), (adj, a, lo, hi, c)
                        paths += 1
    print(f'{instances} graph/margin instances; {accepted} accept; '
          f'{instances-accepted} reject; {paths} signed paths checked')
    # A five-entry row: all three distinct signed coefficients tie at t=1/2.
    path = [{1}, {0, 2}, {1, 3}, {2, 4}, {3}]
    c, margin = [0, 3, 1, -1, 0], [0, 1, 1, 1, 0]
    order = common_order(path, {1, 2, 3}, margin, margin)
    assert order is not None
    assert check_path(path, c, margin, margin, ((v, s) for _, v, s in schedule(order, c)))
    assert not check_path(path, c, margin, margin, [(1, 1), (1, 1), (2, 1), (3, -1), (1, 1)])
    assert recover_script(path, order, [0]*5, [4, -5, 0, 3, -1]) is None  # passive mismatch
    assert recover_script(path, order, [0]*5, [0, -1, 0, 0, 1]) is None  # fractional active solve
    for m in range(3, 11):
        active = set(range(m))
        clique = [active - {v} for v in range(m)] + [{0}]
        clique[0].add(m)
        pad = [len(ns)-1 for ns in clique]
        assert common_order(clique, active, pad, pad) is None
        more = pad[:]
        more[1] += 1
        for lo, hi in ((more, pad), (pad, more)):
            order = common_order(clique, active, lo, hi)
            assert order is not None and check_path(clique, [1]*m+[0], lo, hi,
                                                   ((v, 1) for v in order))
    for adj, active, lo, hi in (([{1}, {0}], {0, 1}, [1, 1], [1, 1]),
                                (path, {1, 2, 3}, [0]*5, margin),
                                ([{1}, set()], {0}, [1, 1], [1, 1])):
        try:
            common_order(adj, active, lo, hi)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid theorem input was not rejected')
    print('script recovery, domain guards, mixed-sign tie and clique obstructions/repairs passed')


if __name__ == '__main__':
    main()
