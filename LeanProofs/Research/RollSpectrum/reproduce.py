"""Independent checks of the roll example; run with Python 3, no packages."""
from collections import Counter
from fractions import Fraction as F
from math import pi, sqrt


# a + b*sqrt(3); enough operations for exact transfer matrices.
def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c + 3*b*d, a*d + b*c


def mm(A, B):
    return tuple(add(mul(A[2*i], B[j]), mul(A[2*i+1], B[2+j]))
                 for i in range(2) for j in range(2))


def schedules(n, guard=0):
    prefix = 'J' * (4*guard)
    u = prefix + 'J' * (4*n+1)
    # Read left to right in time: CJ acts as J*C; JC acts as C*J.
    v = prefix + 'JC'*n + 'R' + 'CJ'*n
    return [''.join(v if bit == '1' else u for bit in bits)
            for bits in ('00100111', '00011011')]


def check_observations(a, b, k):
    N = len(a)
    assert N == len(b)
    for lag in range(N):
        assert Counter(zip(a, a[lag:]+a[:lag])) == Counter(zip(b, b[lag:]+b[:lag]))
    for d in {1, k}:
        assert Counter((a+a)[i:i+d] for i in range(N)) == Counter((b+b)[i:i+d] for i in range(N))


def transfers(w, h):
    q = F(4*h+3, 4*h+1)
    r = F(12*h+2, 12*h+3)
    z, o = (0, 0), (1, 0)
    matrices = {'J': (z, o, (-1, 0), z), 'C': (z, (-1/q, 0), (q, 0), z),
                'R': ((F(1, 2), 0), (0, 1/(2*r)), (0, -r/2), (F(1, 2), 0))}
    M = o, z, z, o
    for c in w:
        M = mm(matrices[c], M)
    return M


def numerical_flow(w, steps):
    # Integrate the actual second-order ODE, rather than multiplying the symbolic cells.
    dt = pi/(2*steps)
    def run(x, v):
        for cell in w:
            k = {'J': 1, 'C': 9, 'R': 4/9}[cell]
            for _ in range(steps):
                v1, a1 = v, -k*x
                v2, a2 = v+dt*a1/2, -k*(x+dt*v1/2)
                v3, a3 = v+dt*a2/2, -k*(x+dt*v2/2)
                v4, a4 = v+dt*a3, -k*(x+dt*v3)
                x += dt*(v1+2*v2+2*v3+v4)/6
                v += dt*(a1+2*a2+2*a3+a4)/6
        return x, v
    return run(1, 0)[0] + run(0, 1)[1]


if __name__ == '__main__':
    for n, h in [(1, 0), (4, 1), (20, 10)]:
        a, b = schedules(n)
        check_observations(a, b, 4*n+1)
        A, B = transfers(a, h), transfers(b, h)
        stable, unstable = add(A[0], A[3]), add(B[0], B[3])
        assert stable == (-1, 0) and unstable[1] == 0 and unstable[0] < -2
        q, r = F(4*h+3, 4*h+1), F(12*h+2, 12*h+3)
        Z = q**(2*n)
        assert unstable[0] == 2 - 3*(Z/(2*r)+r/(2*Z))**2
        print(f'h={h}, n={n}, period={len(a)}, window={4*n+1}, '
              f'traces: {float(stable[0]):.6f}, {float(unstable[0]):.6f}')
    for k, n in [(1, 2), (5, 4), (17, 3)]:
        a, b = schedules(n, guard=k)
        d = 4*k+4*n+1
        assert len(a) == len(b) == 8*d
        def windows(w):
            return [(w+w)[i:i+k] for i in range(len(w))]
        u, v = windows(a), windows(b)
        for lag in range(len(u)):
            assert Counter(zip(u, u[lag:]+u[:lag])) == Counter(zip(v, v[lag:]+v[:lag]))
        def triples(w):
            return sum(all(w[(i+j*d) % len(w)] == 'R' for j in range(3)) for i in range(len(w)))
        assert (triples(a), triples(b)) == (1, 0)
        print(f'guarded k={k}, n={n}: all paired window histograms match; R triples: 1 vs 0')
    for word in schedules(1):
        M = transfers(word, 0)
        exact, radical = add(M[0], M[3])
        x = float(exact) + sqrt(3)*float(radical)
        t = numerical_flow(word, 512)
        assert abs(t-x) < 2e-6
        print(f'ODE integration: {t:.8f}; exact: {x:.8f}')
