from itertools import product
from math import prod
from random import Random


def cycle_cost(edges, t):
    return sum((abs(t - a) + c - 1) // c for a, c in edges)


def compile_exclusions(exclusions, period):
    edges = [(0, 1), (period - 1, 1)]
    baseline = period - 1
    for cap, forbidden in exclusions:
        assert cap >= 2 and period % cap == 0
        left = -((1 - forbidden) % cap)
        edges.extend(((left, cap), (left + 2 * period + 2, cap)))
        baseline += 2 * (period // cap) + 1
    return edges, baseline


def equal_cap_optimum(offsets, cap):
    qs_ss = [divmod(a, cap) for a in offsets]
    coords = sorted({q + step for q, _ in qs_ss for step in (-1, 0, 1)})
    rank = {q: i for i, q in enumerate(coords)}
    leaves = 1 << (len(coords) - 1).bit_length()
    counts, sums = [0] * (2 * leaves), [0] * (2 * leaves)

    def add(q, sign):
        i = leaves + rank[q]
        while i:
            counts[i] += sign
            sums[i] += sign * q
            i //= 2

    def median_cost(delta):
        i, rank_needed = 1, len(offsets)
        below, below_sum = 0, 0
        while i < leaves:
            i *= 2
            if counts[i] < rank_needed:
                rank_needed -= counts[i]
                below += counts[i]
                below_sum += sums[i]
                i += 1
        k = coords[i - leaves]
        distance = k * below - below_sum + sums[1] - below_sum - k * (counts[1] - below)
        assert (distance + delta) % 2 == 0
        return (distance + delta) // 2, k

    changes = {}
    delta = 0
    for q, s in qs_ss:
        add(q, 1)
        add(q + int(s != 0), 1)
        delta += int(s != 0)
        if s > 0:
            changes.setdefault(s, []).append((q + 1, q, -1))
        if s + 1 < cap:
            changes.setdefault(s + 1, []).append((q, q - 1, 1))

    cost, k = median_cost(delta)
    best = (cost, k * cap)
    for r, batch in sorted(changes.items()):
        for old, new, step in batch:
            add(old, -1)
            add(new, 1)
            delta += step
        cost, k = median_cost(delta)
        best = min(best, (cost, k * cap + r))
    return best


def check_compilation():
    pairs = 0
    for period in range(2, 29):
        for cap in range(2, period + 1):
            if period % cap:
                continue
            for residue in range(cap):
                edges, baseline = compile_exclusions([(cap, residue)], period)
                for t in range(-period, 3 * period + 3):
                    exact = baseline + int(t % cap == residue)
                    cost = cycle_cost(edges, t)
                    assert cost >= exact and (cost == exact) == (0 <= t < period)
                    pairs += 1
    example, baseline = compile_exclusions([(2, 0), (3, 1)], 6)
    assert baseline == 17 and [cycle_cost(example, t) for t in range(6)] == [18, 18, 18, 17, 19, 17]
    assert [t for t in range(-baseline, baseline + 1) if cycle_cost(example, t) <= baseline] == [3, 5]
    print(f'Modular comparison: {pairs} integer shifts checked, including outside the window.')


def check_parsimony_and_value():
    primes = (3, 5, 7)
    period = prod(primes)
    assignments = list(product(range(2), repeat=3))
    variable = [(p, r) for p in primes for r in range(2, p)]
    clause_residue = {
        assignment: next(t for t in range(period) if tuple(t % p for p in primes) == assignment)
        for assignment in assignments
    }
    for mask in range(1 << len(assignments)):
        falsifiers = {assignment for i, assignment in enumerate(assignments) if mask >> i & 1}
        clauses = [(period, clause_residue[assignment]) for assignment in falsifiers]
        edges, baseline = compile_exclusions(variable + clauses, period)
        actual = {t for t in range(-baseline, baseline + 1) if cycle_cost(edges, t) <= baseline}
        expected = {clause_residue[assignment] for assignment in assignments if assignment not in falsifiers}
        assert actual == expected
        edges, baseline = compile_exclusions(variable * (len(clauses) + 1) + clauses, period)
        offsets = [a for a, _ in edges]
        costs = {t: cycle_cost(edges, t) for t in range(min(offsets), max(offsets) + 1)}
        optimum = min(costs.values())
        assert optimum - baseline == min(int(assignment in falsifiers) for assignment in assignments)
        assert {t for t, value in costs.items() if value == optimum} == (expected or set(clause_residue.values()))
    print('Parsimonious and value-preserving reductions: all 256 three-variable full-width clause subsets.')


def check_equal_caps():
    rng = Random(314159)
    for _ in range(2000):
        n, cap = rng.randrange(3, 22), rng.randrange(1, 90)
        offsets = [rng.randrange(-140, 141) for _ in range(n)]
        edges = [(a, cap) for a in offsets]
        actual, shift = equal_cap_optimum(offsets, cap)
        assert actual == cycle_cost(edges, shift)
        assert actual == min(cycle_cost(edges, t) for t in range(min(offsets), max(offsets) + 1))
    cap = 10**300
    actual, shift = equal_cap_optimum([-2 * cap - 7, 4, 5, cap - 1, cap + 4], cap)
    assert actual == 6 and 4 <= shift <= cap - 1
    print('Equal-cap sweep: 2,000 seeded enumeration comparisons and a 301-digit cap case.')


if __name__ == '__main__':
    check_compilation()
    check_parsimony_and_value()
    check_equal_caps()
