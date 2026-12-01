from functools import cache
from itertools import product


def moves(word):
    for i, x in enumerate(word):
        if i + 1 < len(word) and word[i + 1] == x:
            yield word[:i] + word[i + 2 :]
        if i + 2 < len(word) and word[i + 2] == x != word[i + 1]:
            yield word[:i] + word[i + 3 :]


@cache
def reaches(word, target):
    return word == target or (
        len(word) > len(target) and any(reaches(child, target) for child in moves(word))
    )


def run(start, length):
    return "".join("ABC"[(start + i) % 3] for i in range(length))


def fork(gaps, target, source):
    assert not list(moves(target)), target
    assert all(reaches(gap, "") for gap in gaps), gaps
    assert reaches(source, target), (source, target)
    assert reaches(source, ""), source


for m in (1, 2):
    target = run(0, 6 * m)
    checked = 0
    for size in range(3 * m):
        for letters in product("ABC", repeat=size):
            gap = "".join(letters)
            for cut in range(len(target) + 1):
                assert not reaches(target[:cut] + gap + target[cut:], ""), (m, gap, cut)
                checked += 1
    print(f"m={m}: checked {checked} suboptimal one-gap insertions, including nonerasable gaps")

for start in range(3):
    for m in range(1, 7):
        target = run(start, 6 * m)
        gap = run(start + 4 * m + 1, 2 * m) + run(start + 6 * m + 2, m)
        fork([gap], target, target[: 4 * m] + gap + target[4 * m :])
        if m == 2 and start == 0:
            print(f"one gap: {target[:8]}|{gap}|{target[8:]}")

        cut = 4 * m - 2
        pair = run(start + cut - 2, 1) * 2
        sandwich = target[-2:] + target[-2]
        source = target[:cut] + pair + target[cut:-1] + sandwich + target[-1:]
        fork([pair, sandwich], target, source)
        if m == 2 and start == 0:
            print(f"two gaps: {target[:cut]}|{pair}|{target[cut:-1]}|{sandwich}|{target[-1]}")
        reaches.cache_clear()

print("PASS: all constructed witnesses for 1 <= m <= 6 and all three starting phases")
