"""Exact checks for the weight-three single-check reduction (Python 3)."""

from collections import Counter
from itertools import product, permutations

FIELD = range(3)
LOGICAL = tuple(product(FIELD, repeat=2))


def physical(a, t=0):
    return (a[0], a[1], (t - sum(a)) % 3)


def encoding(a):
    return ((a[0] - a[1]) % 3, a)


def twice_local_h(row, other_row, col, other_col):
    # Twice <row,other_row| I - |Omega><Omega|/2 |col,other_col>.
    return 2 * int(row == col and other_row == other_col) - int(
        row == other_row and col == other_col
    )


def scaled_element(a, b, c, d):
    value = 1
    for entries in zip(a, b, c, d):
        value *= twice_local_h(*entries)
    return value


def check_equal_syndrome():
    count = 0
    for a, b, c, d in product(LOGICAL, repeat=4):
        target = scaled_element(physical(a), physical(b), physical(c), physical(d))
        reduced = scaled_element(encoding(a), encoding(b), encoding(c), encoding(d))
        extra = 6 * int(
            a == c and b == d and a != b and encoding(a)[0] == encoding(b)[0]
        )
        if target != reduced + extra:
            raise ValueError(f"Encoding identity failed at {a, b, c, d}")
        count += 1
    return count


def scaled_eigenvalue(x, z):
    total = 0
    for j in FIELD:
        zeros = sum(a == 0 and (b + j) % 3 == 0 for a, b in zip(x, z))
        total += (-1) ** zeros * 2 ** (3 - zeros)
    return total


def coordinate_label(q, p, t):
    # In the logical coordinates the form is q.p' - p.q'.
    return physical(q, t), (p[0], p[1], 0)


def weight_orbits(t):
    points = {(q, p) for q in LOGICAL for p in LOGICAL}

    def transform(q, p, perm, shear):
        x, z = coordinate_label(q, p, t)
        x = tuple(x[i] for i in perm)
        z = tuple((z[i] + shear[j] * x[j]) % 3 for j, i in enumerate(perm))
        return x[:2], ((z[0] - z[2]) % 3, (z[1] - z[2]) % 3)

    orbits = {}
    while points:
        q, p = next(iter(points))
        orbit = {
            transform(q, p, perm, shear)
            for perm in permutations(range(3))
            for shear in product(FIELD, repeat=3)
        }
        values = {scaled_eigenvalue(*coordinate_label(u, v, t)) for u, v in orbit}
        value = values.pop()
        if values or value in orbits:
            raise ValueError("Eigenvalues and symmetry orbits do not agree")
        orbits[value] = orbit
        points.difference_update(orbit)
    return orbits


def check_nonzero_syndromes():
    expected = {0: 18, 12: 27, 18: 9, 24: 27}
    for t in (1, 2):
        orbits = weight_orbits(t)
        if {v: len(orbit) for v, orbit in orbits.items()} != expected:
            raise ValueError(f"Unexpected orbit sizes for {t}")
        # Negating both physical x and physical z identifies syndromes 1 and 2.
        sign = t
        planes = [
            (36, {((0, 2 * sign % 3), p) for p in LOGICAL}),
            (36, {((sign, sign), p) for p in LOGICAL}),
            (54, {((a, -a % 3), (b, b)) for a, b in LOGICAL}),
        ]
        total = Counter()
        for coefficient, plane in planes:
            for value, orbit in orbits.items():
                total[value] += coefficient * len(plane & orbit)
        if any(total[value] != value * size for value, size in expected.items()):
            raise ValueError(f"Separable decomposition failed for syndrome {t}")


if __name__ == "__main__":
    checked = check_equal_syndrome()
    check_nonzero_syndromes()
    print(f"Equal syndromes: all {checked} scaled matrix entries agree.")
    print("Both unequal syndromes: the three orbit averages equal the Bell spectrum.")
