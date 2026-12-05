"""Exact checks for filled lattice polygons, row intervals and integral chords."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_shared_difference import cross, hull, output


def fill(vertices):
    ring = hull(set(vertices))
    if len(ring) < 3:
        return set()
    xs, ys = zip(*ring)
    return {p for p in product(range(min(xs), max(xs) + 1), range(min(ys), max(ys) + 1))
            if all(cross(ring[i - 1], ring[i], p) >= 0 for i in range(len(ring)))}


def row_data(points):
    low, high = min(y for _, y in points), max(y for _, y in points)
    slices = [[x for x, y in points if y == j] for j in range(low, high + 1)]
    if not all(slices):
        return None
    return [(min(row), max(row)) for row in slices]


def step_intervals(rows):
    return [(lo - old_hi, hi - old_lo)
            for (old_lo, old_hi), (lo, hi) in zip(rows, rows[1:])]


def chord_path(rows, bottom, top):
    height = len(rows) - 1
    band, extra = divmod(top - bottom, height)
    bounds = [(lo - band * i, hi - band * i) for i, (lo, hi) in enumerate(rows)]
    bounds[0] = (bottom, bottom)
    bounds[-1] = (top - band * height, top - band * height)
    xs = [max(lo - max(i - j, 0) for i, (lo, _) in enumerate(bounds))
          for j in range(height + 1)]
    assert xs[0] == bottom and xs[-1] == top - band * height
    assert all(lo <= x <= hi for x, (lo, hi) in zip(xs, bounds))
    assert all(y - x in (0, 1) for x, y in zip(xs, xs[1:]))
    return band, extra, height


def chord_types(rows):
    return {chord_path(rows, b, t)
            for b in range(rows[0][0], rows[0][1] + 1)
            for t in range(rows[-1][0], rows[-1][1] + 1)}


def chord_bound(first, second):
    if second[0] < first[0]:
        return chord_bound(second, first)
    m, a, r = first
    n, b, s = second
    if m == n:
        return 0
    if n == m + 1:
        return (r - a) * b
    return (n - m - 1) * r * s + r * b - s * a


def geometry(points):
    rows = row_data(points)
    return points, rows, step_intervals(rows), chord_types(rows)


def check(first, second):
    p, _, steps_p, chords_p = first
    q, _, steps_q, chords_q = second
    actual = output(p, q)
    full = fill(actual)
    holes = full - actual
    assert row_data(actual) == row_data(full)
    ring = hull(actual)
    assert all(all(cross(ring[i - 1], ring[i], z) > 0 for i in range(len(ring)))
               for z in holes)
    gaps = sum(max(0, xlo - yhi - 1, ylo - xhi - 1)
               for xlo, xhi in steps_p for ylo, yhi in steps_q)
    via_chords = min(chord_bound(u, v) for u in chords_p for v in chords_q)
    assert len(holes) <= gaps <= via_chords
    return len(holes), gaps


def main():
    vertices = list(product(range(3), range(3)))
    cases = {frozenset(fill(choice)) for choice in combinations(vertices, 3)}
    sets = [geometry(p) for p in sorted(cases, key=lambda a: sorted(a))
            if p and row_data(p)]
    count = tight_positive = 0
    for first, second in combinations_with_replacement(sets, 2):
        holes, bound = check(first, second)
        count += 1
        tight_positive += int(holes > 0 and holes == bound)

    p = fill([(0, 0), (4, 1), (2, 5), (-1, 2)])
    q = fill([(0, 0), (3, 2), (4, 7), (-1, 4)])
    assert check(geometry(p), geometry(q))[0] == 0
    mixture = output(output(p, q), q)
    assert mixture == fill(mixture)
    skew_a = fill([(0, 0), (1, 0), (0, 6)])
    skew_b = fill([(0, 0), (1, 0), (24, 6)])
    separated = check(geometry(skew_a), geometry(skew_b))
    assert separated[0] > 0 and separated[0] == separated[1]
    print(f"{count} lattice triangle pairs, {tight_positive} positive exact bounds.")
    print(f"Separated chords: actual and bounded holes {separated}.")
    print(f"Three-polygon sum has all {len(mixture)} lattice sites.")


if __name__ == "__main__":
    main()
