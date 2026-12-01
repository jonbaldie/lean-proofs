#!/usr/bin/env python3
"""Replay the three-cell, two-degree-of-freedom example using exact arithmetic."""
from fractions import Fraction as Q
from itertools import product


def admissible(x):
    return all(x[i] + x[(i + 1) % 3] <= 1 for i in range(3))


def profile_grid(d):
    return product((Q(j, d) for j in range(d + 1)), repeat=3)


def equilibrium(x):
    axial_1, axial_2, coupled = (2 - t for t in x)
    off = coupled / 4
    a, b = axial_1 + off, axial_2 + off
    determinant = a * b - off * off
    assert determinant > 0
    u1, u2 = (b - off) / determinant, (a - off) / determinant
    assert a * u1 + off * u2 == off * u1 + b * u2 == 1
    return u1, u2


def worst(denominators):
    return max(
        (sum(equilibrium(x)), x)
        for d in denominators
        for x in profile_grid(d)
        if admissible(x)
    )


def main():
    binary, binary_x = worst([1])
    complete, complete_x = worst([1, 2])
    gate = Q(7, 8)
    assert binary == Q(6, 7)
    assert complete == Q(8, 9) and complete_x == (Q(1, 2),) * 3
    assert binary < gate < complete
    for label, score, profile in [
        ('binary', binary, binary_x), ('complete', complete, complete_x)
    ]:
        print(f'{label}: {score} at ({", ".join(map(str, profile))})')
    print(f'gate: {gate} (binary passes; complete fails)')


if __name__ == '__main__':
    main()
