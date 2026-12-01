"""Exact finite checks of the deck fiber, physical window laws, and detuned traces.

Run: python3 LeanProofs/Research/RollThree/reproduce.py (standard library only).
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

QUIET = '000101001000111010110111'
GROWING = '010100110000101011001111'


def orbit(w):
    return {v[i:] + v[:i] for v in (w, w[::-1]) for i in range(len(v))}


def positions(w):
    return sum((c == '1') << i for i, c in enumerate(w))


def shifted(mask, n, j):
    j %= n
    return ((mask >> j) | (mask << (n - j))) & ((1 << n) - 1)


def count(mask):
    return bin(mask).count('1')


def deck(w):
    x, n = positions(w), len(w)
    return tuple(count(x & shifted(x, n, j)) for j in range(n))


def check_fiber():
    target, fiber = deck(QUIET), set()
    assert target == deck(GROWING) and target[0] == 12 and target[12] == 0
    # Those last two conditions force one occupied site per antipodal pair.
    for bits in product('01', repeat=12):
        half = ''.join(bits)
        w = half + half.translate(str.maketrans('01', '10'))
        if deck(w) == target:
            fiber.add(w)
    q, g = orbit(QUIET), orbit(GROWING)
    assert q.isdisjoint(g) and fiber == q | g and len(q) == len(g) == 48
    print('Reference fiber: 96 labelled words; two dihedral classes of 48.')


def encode(w, k, n):
    blocks = {'0': 'J' * (4*n + 1), '1': 'JC' * n + 'R' + 'CJ' * n}
    return ''.join('J' * (4*k) + blocks[b] for b in w)


def window_masks(w, k):
    masks = defaultdict(int)
    for i in range(len(w)):
        masks[(w+w)[i:i+k]] |= 1 << i
    return masks


def check_windows(k, n):
    u, v = (encode(w, k, n) for w in (QUIET, GROWING))
    m = len(u)
    p, q = window_masks(u, k), window_masks(v, k)
    assert p.keys() == q.keys()
    # Maximal windows suffice: shorter observed windows are their prefixes.
    shifts = {key: [(shifted(p[key], m, j), shifted(q[key], m, j))
                    for j in range(m)] for key in p}
    for a, b, c in product(p, repeat=3):
        for pb, qb in shifts[b]:
            a1, a2 = p[a] & pb, q[a] & qb
            for pc, qc in shifts[c]:
                assert count(a1 & pc) == count(a2 & qc)
    d = m // 24
    out = [sum(all(w[(i+j*d) % m] == 'R' for j in range(4)) for i in range(m))
           for w in (u, v)]
    assert out == [0, 1]
    print(f'k={k}, n={n}: all triple-window histograms agree at all lag pairs; R quartets {out}.')


def mul(p, q):
    a,b,c,d = p
    e,f,g,h = q
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def physical_traces(k, n, q, r, c, s):
    assert c*c + s*s == 1
    matrices = {'J': (0,1,-1,0), 'C': (0,-1/q,q,0), 'R': (c,s/r,-s*r,c)}
    def transfer(bits):
        v = (1,0,0,1)
        for cell in encode(bits, k, n):
            v = mul(matrices[cell], v)
        assert v[0]*v[3] - v[1]*v[2] == 1
        return v[0]+v[3]
    y, z = 2*c, -s*(q**(2*n)/r + r/q**(2*n))
    quiet = 2 - (y*z*(y*y-1)*(z*z-1))**2
    growing = quiet + y*y*(y*y+z*z-4)*((y*y-1)*(z*z-1)+1)**2
    assert (transfer(QUIET), transfer(GROWING)) == (quiet, growing)


if __name__ == '__main__':
    check_fiber()
    check_windows(1, 1)
    check_windows(2, 0)
    for a,b in [(1,3), (3,5), (5,8), (9,17)]:
        # Rational parametrization of the unit circle; no floating-point traces.
        p = F(a,b)
        for k,n in [(0,0), (1,2), (4,3)]:
            physical_traces(k,n,F(5,4),F(7,8),(1-p*p)/(1+p*p),2*p/(1+p*p))
    print('Exact rational detuned cell products agree with both discriminants in 12 cases.')
