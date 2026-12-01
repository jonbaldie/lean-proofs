from itertools import product


def local_costs(limit, d):
    return {
        (a, b): min(
            u + v
            for u, v in product(range(a + 1), range(b + 1))
            if d * (u * b + v * a) >= (d + 1) * a * b
        )
        for a, b in product(range(1, limit + 1), repeat=2)
    }


def brute_costs(limit, nmax, local):
    states = {(0, 0): 0}
    for n in range(1, nmax + 1):
        next_states = {}
        for (a, b), cost in states.items():
            for x, y in product(range(1, limit - a + 1), range(1, limit - b + 1)):
                key = (a + x, b + y)
                candidate = cost + local[x, y]
                next_states[key] = min(next_states.get(key, candidate), candidate)
        states = next_states
        for total in range(n, limit + 1):
            yield n, total, states[total, total]


def split_cost(d, r, m):
    return (max(0, r - m * (d - 1)) + d - 1) // d


def main():
    checked = 0
    for d in range(1, 11):
        local = local_costs(18, d)
        for (a, b), cost in local.items():
            assert cost == min(a, b) + (max(a, b) + d - 1) // d, (d, a, b, cost)
        for n, total, cost in brute_costs(18, 7, local):
            if n < 2:
                assert cost >= total, (d, n, total, cost)
                continue
            r = total - n
            charges = [split_cost(d, r, m) + split_cost(d, r, n - m) for m in range(1, n)]
            assert cost == 2 * n + min(charges), (d, n, total, cost, charges)
            assert charges[n // 2 - 1] <= min(charges) + 1, (d, n, total, charges)
            checked += 1

    rows = [(8, 1, 2, 0), (1, 4, 1, 3), (1, 4, 1, 3), (1, 2, 1, 1)]
    assert all(0 <= u <= a and 0 <= w <= b and 4 * (u * b - w * a) >= a * b
               for a, b, u, w in rows)
    assert sum(a for a, _, _, _ in rows) == sum(b for _, b, _, _ in rows) == 11
    assert sum(w - u for _, _, u, w in rows) == 2
    print(f"Verified {checked} unrestricted optima and the four-stratum witness.")


if __name__ == "__main__":
    main()
