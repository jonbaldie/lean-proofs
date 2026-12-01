#!/usr/bin/env python3
"""Check the two compliance examples using exact fractions and finite grids."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def reading(x, r, i):
    return sum(x[r]) - x[r][i] + (x[r + 1][0] if r + 1 < len(x) else 0)


def fits(x, bands):
    return all(0 <= a <= 1 for row in x for a in row) and all(
        (lo is None or lo <= g) and (hi is None or g <= hi)
        for r, row in enumerate(bands)
        for i, (lo, hi) in enumerate(row)
        for g in [reading(x, r, i)]
    )


def grid_maximum(bands, denominators):
    # Enumerate a course at a time from the terminal course; its readings
    # depend on the successor only through the successor reference value.
    best = None
    for d in denominators:
        values = [Q(i, d) for i in range(d + 1)]
        successors = {Q(0)}
        for row in reversed(bands):
            refs = set()
            for cells in product(values, repeat=len(row)):
                s = sum(cells)
                for t in successors:
                    if all(
                        (lo is None or lo <= s - cell + t)
                        and (hi is None or s - cell + t <= hi)
                        for cell, (lo, hi) in zip(cells, row)
                    ):
                        refs.add(cells[0])
                        break
            successors = refs
        if successors:
            best = max(max(successors), best) if best is not None else max(successors)
    return best


def main():
    lo, hi, top = (0, 1), (1, 2), (2, 3)
    passing = ((hi, lo, lo, lo), (lo, hi, hi, hi))
    failing = ((hi, lo, lo, hi), (hi, top, top, hi))
    denominators = {prod(ks) for ks in product(range(1, 4), repeat=2)}
    u, v = [grid_maximum(bands, denominators) for bands in (passing, failing)]
    assert (u, v) == (Q(2, 9), Q(1, 4))
    assert u < v and v - u == Q(1, 36) and (u + v) / 2 == Q(17, 72)
    assert 1 / (2 - u) < Q(72, 127) < 1 / (2 - v)
    print(f"Width-one plans: maxima {u}, {v}; shared report {(u+v)/2}; work {1/(2-u)}, {1/(2-v)}")

    cap = (1, 1)
    example = ((cap, cap, cap), ((None, 1), cap, cap))
    assert fits(((0, 0, 0), (1, 0, 0)), example)
    assert fits(((Q(1, 4),) * 3, (Q(1, 2),) * 3), example)
    coarse, exact = [grid_maximum(example, ds) for ds in ((1, 2, 3), (1, 2, 4))]
    assert (coarse, exact) == (0, Q(1, 4))
    assert 1 / (2 - coarse) < Q(8, 15) < 1 / (2 - exact)
    print(f"Small-cutoff check: work {1/(2-coarse)} versus exact {1/(2-exact)}")


if __name__ == "__main__":
    main()
