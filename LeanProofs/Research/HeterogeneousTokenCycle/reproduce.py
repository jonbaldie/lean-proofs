from fractions import Fraction
from functools import cache
from math import comb


def grid(p, q, a, b, xmax, ymax):
    counts = [[0] * (ymax + 1) for _ in range(xmax + 1)]
    for x in range(xmax + 1):
        for y in range(ymax + 1):
            if y <= a + p * x and x <= b + q * y:
                counts[x][y] = int(x == y == 0) + (
                    counts[x - 1][y] if x else 0
                ) + (counts[x][y - 1] if y else 0)
    return counts


def one_wall(p, h, m):
    t = (p + 1) * m + h + 1
    return (h + 1) * comb(t, m) // t


def first_exits(p, q, a, b, terms):
    counts = grid(p, q, a, b, b + q * (terms - 1), terms - 1)
    for k in range(terms):
        x, y = b + q * k + 1, k
        yield counts[x - 1][y], x, y, a + p * x - y


def constant_interval(p, q, a, b, terms):
    partial = 1 - sum(
        Fraction(c * (h + 1) * p**y, (a + 1) * (p + 1) ** (x + y))
        for c, x, y, h in first_exits(p, q, a, b, terms)
    )
    r = p * Fraction(2, p + 1) ** (q + 1)
    d0, d1 = a + 1 + p * (b + 1), p * q - 1
    tail = (
        Fraction(2, p + 1) ** (b + 1)
        * r**terms
        / (a + 1)
        * ((d0 + d1 * terms) / (1 - r) + d1 * r / (1 - r) ** 2)
    )
    return partial - tail, partial


def firing_count(p, q, a, b, n):
    @cache
    def visit(u, v):
        if (u, v) == (a, b):
            return 1
        return (visit(u - p, v + 1) if u >= p else 0) + (
            visit(u + 1, v - q) if v >= q else 0
        )

    return visit(0, b + q * a + (p * q - 1) * n)


def main():
    for p, q, a, b in ((2, 3, 1, 1), (3, 2, 0, 1), (4, 4, 2, 0), (2, 2, 0, 0)):
        counts = grid(p, q, a, b, 6, a + p * 6)
        observed = []
        for n in range(7):
            full = counts[n][a + p * n]
            assert full == firing_count(p, q, a, b, n)
            lost = sum(
                c * one_wall(p, h, n - x)
                for c, x, y, h in first_exits(p, q, a, b, n + 1)
                if x <= n and y <= a + p * n
            )
            assert full + lost == one_wall(p, a, n)
            observed.append(full)
        print(f"{p, q, a, b}: {observed}")
    low, high = constant_interval(2, 3, 1, 1, 40)
    lo, hi = '0.63119273112762', '0.63119273112764'
    assert Fraction(lo) < low <= high < Fraction(hi)
    print(f"(2, 3, 1, 1): certified interval ({lo}, {hi})")


if __name__ == "__main__":
    main()
