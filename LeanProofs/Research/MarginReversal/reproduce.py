#!/usr/bin/env python3
from itertools import combinations_with_replacement, product
from random import Random


def certificate(caps):
    xs = sorted(caps, reverse=True)
    suffix = [0] * (len(xs) + 1)
    for i in range(len(xs) - 1, 0, -1):
        suffix[i] = xs[i] + suffix[i + 1]
    bounds = [min(2 * suffix[i + 1], suffix[1] - xs[i]) for i in range(1, len(xs))]
    gap = max((xs[i] - suffix[i + 1] for i in range(1, len(xs))), default=0)
    if not bounds:
        return xs, 0, gap, set()

    pivot = 1 + max(range(len(bounds)), key=bounds.__getitem__)
    twice_target = bounds[pivot - 1]
    team_b = {pivot}
    for i in range(pivot + 1, len(xs)):
        x, rest = xs[i], suffix[i + 1]
        if twice_target <= 2 * rest:
            continue
        if 2 * x <= twice_target:
            team_b.add(i)
            twice_target -= 2 * x
        elif twice_target <= rest + x:
            team_b.update(range(i + 1, len(xs)))
            break
        else:
            team_b.add(i)
            break
    return xs, bounds[pivot - 1], gap, team_b


def surviving_load(xs, team_b):
    return min(
        min(sum(x for i, x in enumerate(xs) if i != d and i not in team_b),
            sum(x for i, x in enumerate(xs) if i != d and i in team_b))
        for d in range(len(xs))
    )


def exact_by_deletion(xs):
    return max(surviving_load(xs, {i for i, b in enumerate(mask, 1) if b})
               for mask in product((False, True), repeat=len(xs) - 1))


def exact_by_subset_dp(caps):
    xs = sorted(caps)
    total = sum(xs[:-1])
    sums = {0}
    best = 0
    for pivot in xs[:-1]:
        best = max(best, max(min(s, total - pivot - s) for s in sums))
        sums |= {pivot + s for s in sums}
    return best


def check(caps, brute):
    xs, upper, gap, team_b = certificate(caps)
    exact = exact_by_subset_dp(caps)
    if brute:
        assert exact == exact_by_deletion(xs), caps
    actual = surviving_load(xs, team_b)
    assert 2 * actual <= 2 * exact <= upper <= 2 * actual + gap, caps
    return upper, gap, exact, actual


def main():
    count = 0
    for n in range(1, 8):
        for caps in combinations_with_replacement(range(7), n):
            check(caps, brute=True)
            count += 1
    print(f"{count} sorted multisets: exact subset DP and certificate vs. literal one-position deletions")
    rng = Random(20261201)
    for _ in range(128):
        check([rng.randint(0, 150) for _ in range(70)], brute=False)
    print("128 dense integer inputs: certificate vs. exact subset DP")
    assert check(range(1, 11), brute=True) == (38, 1, 19, 19)
    for d in (1, 2, 37):
        assert check([d] * 3, brute=True) == (d, d, 0, 0)
    print("Worked instance and tightness family checked")


if __name__ == "__main__":
    main()
