"""Replay the split-cycle example by rational elimination, not the phase formula."""

from fractions import Fraction as Q
from itertools import combinations, product


CELLS = range(6)
EDGES = [(i, j) for i, j in combinations(CELLS, 2) if (i - j) % 5 in (1, 4)]
PRICE = [Q(1, 10) if i % 5 == 0 else Q(1, 5) for i in CELLS]
METRIC = [w / 8 for w in PRICE] + [Q(5, 16) * PRICE[i] * PRICE[j] for i, j in EDGES]
SUPPORT = [{i} | {6 + k for k, e in enumerate(EDGES) if i in e} for i in CELLS]
LOAD = [d * (1 if j < 6 else 2) for j, d in enumerate(METRIC)]


def feasible(x):
    return all(x[i] + x[j] <= 1 for i, j in EDGES)


def compliance(x):
    n = len(METRIC)
    system = [[METRIC[r] if r == c else Q(0) for c in range(n)] + [LOAD[r]]
              for r in range(n)]
    for i, loss in enumerate(x):
        for r, c in product(SUPPORT[i], repeat=2):
            system[r][c] -= loss * METRIC[r] * METRIC[c] / PRICE[i]
    for j in range(n):
        pivot = system[j][j]
        assert pivot > 0
        for r in range(j + 1, n):
            if system[r][j]:
                q = system[r][j] / pivot
                for c in range(j, n + 1):
                    system[r][c] -= q * system[j][c]
    u = [Q(0)] * n
    for r in reversed(range(n)):
        u[r] = (system[r][-1] - sum(system[r][c] * u[c] for c in range(r + 1, n))) / system[r][r]
    return sum(b * v for b, v in zip(LOAD, u))


def maximum(levels):
    return max(compliance(x) for x in product(levels, repeat=6) if feasible(x))


if __name__ == '__main__':
    binary = maximum((0, 1))
    full = maximum((0, Q(1, 2), 1))  # Half-integrality suffices for the continuous maximum.
    assert binary == Q(9, 20) < Q(91, 200) < full == Q(6, 13)
    assert compliance((Q(1, 2),) * 6) == full
    print(f'binary {binary}; limit 91/200; full {full} (attained at all-half)')
