"""Exact all-tilt checks for the equal-length one-sided slice functional.

Each tested integer sequence is checked at every critical rational tilt and on
every intervening interval. Run with Python 3; only the standard library is used.
"""

from fractions import Fraction
from itertools import combinations, product


def lower_faces(values):
    """Return the maximal lower faces and every sampled index on each."""
    vertices = []
    for j in range(len(values)):
        while len(vertices) >= 2:
            h, i = vertices[-2:]
            if (values[i] - values[h]) * (j - i) < (values[j] - values[i]) * (i - h):
                break
            vertices.pop()
        vertices.append(j)
    faces = {}
    for i, j in zip(vertices, vertices[1:]):
        slope = Fraction(values[j] - values[i], j - i)
        faces[slope] = {
            k
            for k in range(i, j + 1)
            if (values[k] - values[i]) * (j - i) == (values[j] - values[i]) * (k - i)
        }
    return faces


def critical_tilts(a, faces):
    n = len(a) - 1
    events = {p - q for p in faces for q in faces}
    for k in range(1, 2 * n):
        offsets = [(j, a[k - j] + a[j]) for j in range(max(0, k - n), min(k, n) + 1)]
        for (i, v), (j, w) in combinations(offsets, 2):
            events.add(Fraction(v - w, j - i))
    return sorted(events)


def check_profile(a):
    n = len(a) - 1
    faces = lower_faces(a)
    contacts = set.union(*faces.values())
    defect = n + 1 - len(contacts)
    events = critical_tilts(a, faces)
    tests = events + [(x + y) / 2 for x, y in zip(events, events[1:])]
    tests += [events[0] - 1, events[-1] + 1]
    resonant = 0
    positive_excess = 0
    for tilt in tests:
        p, q = tilt.numerator, tilt.denominator
        b = [q * v + p * j + 7 for j, v in enumerate(a)]  # a nonzero intercept
        b_faces = lower_faces(b)
        assert set.union(*b_faces.values()) == contacts
        excess = 0
        shared = False
        for slope, u in faces.items():
            v = b_faces.get(q * slope)
            if v is None:
                continue
            shared = True
            levels = {i + j for i in u for j in v}
            staircase = {min(u) + j for j in v} | {i + max(v) for i in u}
            assert staircase <= levels and len(staircase) == len(u) + len(v) - 1
            excess += len(levels) - len(staircase)
        resonant += bool(tilt and shared)
        positive_excess += bool(tilt and excess)

        mins = []
        low_ranks = high_ranks = 0
        for k in range(2 * n + 1):
            vals = {q * a[k - j] + b[j] for j in range(max(0, k - n), min(k, n) + 1)}
            mins.append(min(vals))
            u, v = k // 2, (k + 1) // 2
            low, high = sorted((q * a[u] + b[v], q * a[v] + b[u]))
            low_ranks += sum(x < low for x in vals)
            high_ranks += sum(x < high for x in vals)
        sum_defect = 2 * n + 1 - len(set.union(*lower_faces(mins).values()))
        phi = low_ranks + high_ranks + sum_defect - 4 * defect
        assert sum_defect == 2 * defect - excess, (a, tilt)
        assert low_ranks >= defect + excess, (a, tilt)
        assert high_ranks >= low_ranks + (n if tilt else 0), (a, tilt)
        assert phi >= excess + (n if tilt else 0), (a, tilt, phi, excess)
    return len(tests), resonant, positive_excess


def main():
    if not __debug__:
        raise RuntimeError("Run the checker without Python's optimize flag.")
    cases = tests = resonances = positive_excess = 0
    examples = [
        tuple(v) for n in range(1, 6) for v in product((-1, 0, 1), repeat=n + 1)
    ]
    # Include long collinear contact runs on simultaneous, unequal edge slopes.
    examples += [
        (0, 0, 1, 0, 0, 1, 2, 4, 6),
        (0, 0, 1, 0, 0, 1, 3, 2, 3, 4, 5, 6, 7),
        (0, 0, 0, 1, 0, 1, 2, 4, 4, 6, 6, 7),
    ]
    for a in examples:
        count, shared, extra = check_profile(a)
        cases += 1
        tests += count
        resonances += shared
        positive_excess += extra
    # Sharpness at positive tilt: odd/even exposed slopes are disjoint.
    for n in range(1, 34):
        ranks = 0
        for k in range(2 * n + 1):
            i, j = k // 2, (k + 1) // 2
            s = {t * t + (k - t) ** 2 + t for t in range(max(0, k - n), min(k, n) + 1)}
            base = i * i + j * j
            ranks += sum(v < base + i for v in s) + sum(v < base + j for v in s)
        assert ranks == n
    assert positive_excess > 0
    print(f"{cases} profiles, {tests} exact breakpoint and interval tests.")
    print(
        f"{resonances} nonzero resonant tilts; {positive_excess} with positive contact excess."
    )


if __name__ == "__main__":
    main()
