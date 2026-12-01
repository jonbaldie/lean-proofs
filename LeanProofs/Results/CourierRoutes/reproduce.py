from itertools import product


def envelopes(windows):
    return tuple(
        (max(a - abs(i - j) for j, (a, _) in enumerate(windows)),
         min(b + abs(i - j) for j, (_, b) in enumerate(windows)))
        for i in range(len(windows))
    )


def predicted(windows):
    bounds = envelopes(windows)
    if any(a > b for a, b in bounds):
        return set()
    phases = [(i + a) % 2 for i, (a, b) in enumerate(bounds) if a == b]
    least = sum(p != q for p, q in zip(phases, phases[1:]))
    height = bounds[0][0]
    most = 0
    for lo, hi in bounds[1:]:
        new = max(lo, min(height, hi))
        most += new == height
        height = new
    return set(range(least, most + 1, 2))


def routes(windows):
    start = windows[0][0]
    for steps in product((-1, 0, 1), repeat=len(windows) - 1):
        height = start
        for step, (lo, hi) in zip(steps, windows[1:]):
            height += step
            if not lo <= height <= hi:
                break
        else:
            yield steps


def observed(windows):
    return {steps.count(0) for steps in routes(windows)}


def main():
    intervals = tuple((lo, hi) for lo in range(-1, 2) for hi in range(lo, 2))
    checked = 0
    for length in range(1, 7):
        for inner in product(intervals, repeat=length - 1):
            for end in range(-1, 2):
                windows = ((0, 0), *inner, (end, end))
                actual, expected = observed(windows), predicted(windows)
                assert actual == expected, (windows, actual, expected)
                checked += 1
    for windows, expected in (
        (((-4, -4),), {0}),
        (((0, 0), (2, 2)), set()),
        (((0, 0), (-2, 0), (1, 2), (1, 1)), {2}),
        (((-5, -5), (-7, -5), (-4, -3), (-4, -4)), {2}),
    ):
        assert observed(windows) == expected == predicted(windows), windows
    example = ((0, 0), (-1, 1), (-1, 1), (0, 0), (-1, 1), (0, 0),
               (0, 1), (0, 1), (1, 1))
    counts = {f: 0 for f in sorted(observed(example))}
    for steps in routes(example):
        counts[steps.count(0)] += 1
    assert counts == {1: 12, 3: 44, 5: 25, 7: 3}, counts
    print(f"Agreed on {checked} corridors with one to six legs.")
    print(f"Worked-example route counts by number of flats: {counts}")


if __name__ == "__main__":
    main()
