"""Rebuild the four-interval arrangement and its segment certificates using integers."""
import argparse
import hashlib
import itertools
import json
import math
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import tempfile


def combine(u, v, sign):
    return tuple(a + sign * b for a, b in zip(u, v))


def normal(u, v):
    row = combine(u, v, -1)
    if min(row) >= 0 or max(row) <= 0:
        return None
    divisor = math.gcd(*row)
    if next(t for t in row if t) < 0:
        divisor = -divisor
    return tuple(t // divisor for t in row)


def arrangement():
    endpoints = [tuple(int(k < i) for k in range(7)) for i in range(8)]
    sums, diffs = [], []
    for i in range(0, 8, 2):
        for j in range(i, 8, 2):
            sums.append((combine(endpoints[i], endpoints[j], 1),
                         combine(endpoints[i + 1], endpoints[j + 1], 1)))
            diffs.append((endpoints[0] if i == j else combine(endpoints[j], endpoints[i + 1], -1),
                          combine(endpoints[j + 1], endpoints[i], -1)))
    normals = {tuple(int(i == k) for i in range(7)) for k in range(7)}
    for family in (sums, diffs):
        entries = set(itertools.chain.from_iterable(family))
        for u, v in itertools.combinations(entries, 2):
            n = normal(u, v)
            if n is not None:
                normals.add(n)
    return sorted(normals)


def union_length(intervals):
    end = 0
    length = 0
    for lo, hi in sorted(intervals):
        length += max(0, hi - max(end, lo))
        end = max(hi, end)
    return length


def lengths(p):
    endpoints = [0, *itertools.accumulate(p)]
    intervals = list(zip(endpoints[::2], endpoints[1::2]))
    sums = [(a + c, b + d) for (a, b), (c, d) in itertools.combinations_with_replacement(intervals, 2)]
    diffs = [(max(0, c - b), d - a) for (a, b), (c, d) in itertools.combinations_with_replacement(intervals, 2)]
    return union_length(sums), 2 * union_length(diffs)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sector(ray):
    return (ray[1] > ray[5], ray[2] > ray[4])


def segment(ray, witness, normals):
    times = {Fraction(0), Fraction(1)}
    for n in normals:
        a, b = dot(n, ray), dot(n, witness)
        if a * b < 0:
            times.add(Fraction(a, a - b))
    samples = []
    for t in sorted(times):
        d, n = t.denominator, t.numerator
        point = [(d - n) * a + n * b for a, b in zip(ray, witness)]
        sum_length, diff_length = lengths(point)
        if sum_length <= diff_length:
            raise ValueError(f"nonpositive segment from {ray} at {t}")
        samples.append([str(t), str(Fraction(sum_length - diff_length, d))])
    return samples


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the stored summary")
    parser.add_argument("--rays", type=Path, help="write all sorted primitive rays, one per line")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    normals = arrangement()
    walls = "".join(" ".join(map(str, w)) + "\n" for w in normals)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "intersections"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        str(here / "intersections.cpp"), "-o", str(binary)], check=True)
        raw = subprocess.run([str(binary)], input=walls.encode(), capture_output=True, check=True).stdout
    rays = [tuple(map(int, line.split())) for line in raw.splitlines()]
    if rays != sorted(set(rays)):
        raise ValueError("intersection list must be sorted and deduplicated")
    witnesses = [(3, 2, 2, 4, 1, 3, 3), (1, 2, 2, 5, 9, 9, 1)]
    witnesses += [p[::-1] for p in witnesses]
    by_sector = {sector(p): p for p in witnesses}
    positives = []
    wall_counts = [0, 0, 0]
    for ray in rays:
        if min(ray) < 0 or math.gcd(*ray) != 1:
            raise ValueError(f"invalid primitive ray {ray}")
        on_gap, on_width = ray[1] == ray[5], ray[2] == ray[4]
        wall_counts[0] += on_gap
        wall_counts[1] += on_width
        wall_counts[2] += on_gap and on_width
        s, d = lengths(ray)
        if s > d:
            if on_gap or on_width:
                raise ValueError(f"positive separation wall ray {ray}")
            witness = by_sector[sector(ray)]
            positives.append({"ray": ray, "lengths": [s, d], "witness": witness,
                              "crossing_time_and_excess": segment(ray, witness, normals)})
    result = {"coordinates": "w a x b y c z", "normal_count": len(normals),
              "normals_sha256": hashlib.sha256(walls.encode()).hexdigest(),
              "ray_count": len(rays), "rays_sha256": hashlib.sha256(raw).hexdigest(),
              "wall_ray_counts": dict(zip(["a=c", "x=y", "both"], wall_counts)),
              "positive_count": len(positives), "positive_segments": positives}
    record = here / "summary.json"
    contents = json.dumps(result, indent=2) + "\n"
    if args.rays:
        args.rays.write_bytes(raw)
    if args.write:
        record.write_text(contents)
    elif contents != record.read_text():
        raise SystemExit("regenerated summary differs from summary.json")
    print(f"{len(normals)} walls, {len(rays)} rays, {len(positives)} positive rays")


if __name__ == "__main__":
    main()
