from itertools import combinations_with_replacement


def stock(p, phases):
    return [sum((q + t) % p for q in phases) for t in range(p)]


def flags(values, threshold):
    return sum(1 << t for t, value in enumerate(values) if value >= threshold)


def observed(p, d):
    masks = set()
    for phases in combinations_with_replacement(range(p), d):
        values = stock(p, phases)
        for threshold in range(max(0, values[0] - d + 1), max(values) + 2):
            masks.add(flags(values, threshold))
    return masks


def admissible(p, d, mask):
    def accepts(t):
        return (mask >> (t % p)) & 1

    entrances = [t for t in range(p) if not accepts(t) and accepts(t + 1)]
    for r in range(p):
        if (not accepts(0) or r < d) and all(
            (r + t * d) % p + d >= p for t in entrances
        ):
            yield r


def synthesize(p, d, mask, r):
    def loss(t):
        return 1 - ((mask >> (t % p)) & 1)

    wraps = [((r + t * d) % p + d) // p + loss(t + 1) - loss(t) for t in range(p)]
    assert min(wraps) >= 0 and sum(wraps) == d
    phases = [p - 1 - t for t, count in enumerate(wraps) for _ in range(count)]
    values = stock(p, phases)
    threshold = max(0, values[0] - r + p * loss(0))
    hub = d + threshold - 1 - values[0]
    assert hub >= 0 and flags(values, threshold) == mask
    return phases, values, threshold, hub


def main():
    cases = witnesses = 0
    for p in range(1, 9):
        for d in range(1, p + 2):
            actual = observed(p, d)
            for mask in range(1 << p):
                offsets = list(admissible(p, d, mask))
                assert (mask in actual) == bool(offsets), (p, d, mask)
                for r in offsets:
                    synthesize(p, d, mask, r)
                cases += 1
                witnesses += len(offsets)
    assert synthesize(7, 3, 0b101, 1) == (
        [6, 4, 2], [12, 8, 11, 7, 10, 6, 9], 11, 1
    )
    print(f"Checked {cases} period-budget-pattern cases by enumeration of phase multisets.")
    print(f"Checked the constructed stocks for {witnesses} passing offsets and the paper's table.")


if __name__ == "__main__":
    main()
