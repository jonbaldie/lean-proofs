from fractions import Fraction
from itertools import product


def pairwise(seq):
    return zip(seq, seq[1:])


def ratio(w, h):
    return max(Fraction(min(w[max(j, i - h):i + 1]), w[j])
               for i in range(len(w)) for j in range(i + 1))


def policy(intervals, w, h):
    x = 0
    out = [x]
    for t, price in enumerate(w):
        end = t
        while end + 1 < len(w) and end < t + h and w[end + 1] > price:
            end += 1
        for lo, hi in reversed(intervals[t:end + 1]):
            x = max(lo, min(hi, x))
        out.append(x)
    return out


def row_from_centers(centers):
    cuts = [b - a for a, b in pairwise((0, *centers))]
    return tuple(b - a for a, b in pairwise((0, *cuts, 0)))


def literal_repairs(row, amplitudes):
    residual = list(row)
    for t, a in enumerate(amplitudes):
        residual[t] -= a
        residual[t + 1] += 2 * a
        residual[t + 2] -= a
    repairs = []
    for t in range(len(residual) - 1):
        repairs.append(residual[t])
        residual[t + 1] += residual[t]
    assert residual[-1] == 0
    return tuple(repairs)


def cost(repairs, w):
    assert len(repairs) == len(w)
    return sum(abs(r) * v for r, v in zip(repairs, w))


def exhaustive():
    checked = 0
    for n in range(1, 5):
        schedules = tuple(product(range(1, 4), repeat=n))
        exact = {(w, h): Fraction(0) for w in schedules for h in range(n)}
        for centers in product((-1, 0, 1), repeat=n):
            row = row_from_centers(centers)
            for radii0 in product((0, 1), repeat=n - 1):
                radii = (*radii0, 0)
                intervals = tuple((p - b, p + b) for p, b in zip(centers, radii))
                repairs = tuple(literal_repairs(row, a)
                                for a in product(*(range(-b, b + 1) for b in radii0)))
                for w in schedules:
                    best = min(cost(r, w) for r in repairs)
                    for h in range(n):
                        x = policy(intervals, w, h)
                        assert all(lo <= z <= hi for z, (lo, hi) in zip(x[1:], intervals))
                        a = tuple(p - z for p, z in zip(centers, x[1:]))
                        assert a[-1] == 0
                        r = tuple(b - a for a, b in pairwise(x))
                        assert r == literal_repairs(row, a[:-1])
                        paid = cost(r, w)
                        assert best != 0 or paid == 0
                        if best:
                            observed = Fraction(paid, best)
                            key = (w, h)
                            exact[key] = max(exact[key], observed)
                        checked += 1
        for (w, h), observed in exact.items():
            assert observed == ratio(w, h), (w, h, observed, ratio(w, h))
    print(f"Exact ratios agreed in {checked} row, budget, price and preview checks.")


def example():
    w = (2, 9, 4, 12)
    centers = (0, 0, 0, 1)
    intervals = ((-1, 1), (-1, 1), (-1, 1), (1, 1))
    row = row_from_centers(centers)
    assert row == (0, 0, 0, 1, -1)
    prices = []
    for h in range(4):
        path = policy(intervals, w, h)
        a = tuple(p - z for p, z in zip(centers, path[1:]))
        prices.append(cost(literal_repairs(row, a[:-1]), w))
    assert prices == [12, 4, 4, 2]
    assert [ratio(w, h) for h in range(4)] == [6, 2, 2, 1]
    print(f"Worked example: target {row}; costs by preview {prices}.")


if __name__ == "__main__":
    example()
    exhaustive()
