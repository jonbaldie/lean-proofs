"""Compare the floor test to exact state search, without external dependencies."""
from itertools import product


def capacity(n, m, d):
    previous, current = (0, 1, 0), (1, 0, 0)
    for _ in range(1, n):
        a, b, c = current
        p, q, r = previous
        previous, current = current, (3*a+p, 3*b+q, 3*c+r+1)
    a, b, c = current
    return min(m, (m - b*m + c*d) // a)


def test(n, k, m, d):
    return m <= d and 3*m <= d + capacity(n, m, d) + capacity(k, m, d)


def starts(depth, m, d):
    states = {(m, first, first) for first in range(-m, m+1)}
    yield {first for _, _, first in states}
    for _ in range(1, depth):
        states = {(center, nxt, first) for left, center, first in states
                  for nxt in range(max(-m, 3*center+left-d), min(m, 3*center+left+d)+1)}
        yield {first for _, _, first in states}


def outputs(row):
    return tuple(3*b+a-c for a, b, c in zip(row, row[1:], row[2:]))


def physical_search(n, k, m, d):
    values = range(-m, m+1)
    return any(all(abs(v) <= d for v in outputs(row[:n] + (m,) + row[n:]))
               for row in product(values, repeat=n+k))


def main():
    count = 0
    for m, d in product(range(11), range(32)):
        exact = dict(enumerate(starts(8, m, d), 1))
        for n, k in product(exact, repeat=2):
            feasible = any(abs(3*m - u - v) <= d for u, v in product(exact[n], exact[k]))
            assert feasible == test(n, k, m, d), (n, k, m, d)
            count += 1
    for n, k, m, d in product(range(1, 4), range(1, 4), range(3), range(7)):
        assert physical_search(n, k, m, d) == test(n, k, m, d), (n, k, m, d)
    for m in range(101):
        relaxed = (9*m+4) // 5
        assert test(2, 2, m, relaxed) == (m%5 != 1)
        assert test(2, 2, m, relaxed+1)
    assert outputs((5, -3, 5, 3, 5)) == (-9, 9, 9)
    assert outputs((1, -1, 2, 1, 1)) == (-4, 4, 4)
    assert outputs((8, -5, 8, 4, 5, 4)) == (-15, 15, 15, 15)
    assert not test(3, 3, 8, 15)
    print(f"Floor test agrees with exact signed-state search on {count} windows.")
    print("Direct physical-row search and all worked witnesses passed.")


if __name__ == "__main__":
    main()
