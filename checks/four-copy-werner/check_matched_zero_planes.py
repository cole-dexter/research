"""Enumerate necessary supports of the normalized nonzero distance-two pivot."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def word(label):
    return tuple(map(int, label))


def distance(first, second):
    return sum(a != b for a, b in zip(first, second))


def mismatch(first, second):
    return tuple((i, a, b) for i, (a, b) in enumerate(zip(first, second)) if a != b)


WORDS = tuple(x for x in product(range(3), repeat=4) if sum(x) % 3 == 0)
A, B, C, D = map(word, ("0000", "1200", "0012", "1212"))
PIVOT = {A, B, C, D}


def survives(support):
    # The two symbols at vertex x denote its line and its orthogonal line.
    # Isotropic lines may be identified with their own orthogonal.
    index = {v: 2 * i for i, v in enumerate(support)}
    parent = list(range(2 * len(support)))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    def merge(i, j):
        i, j = root(i), root(j)
        if i == j:
            return False
        parent[i] = j
        return True

    def relate(x, y, orthogonal):
        i, j = index[x], index[y] ^ orthogonal
        first = merge(i, j)
        second = merge(i ^ 1, j ^ 1)
        return first or second

    def forced_zero(x, y):
        return root(index[x]) == root(index[y] ^ 1)

    for x, y in combinations(support, 2):
        separation = distance(x, y)
        if separation >= 3:
            relate(x, y, 1)
        if separation == 3:
            relate(x, y, 0)

    while True:
        if forced_zero(A, B) or forced_zero(C, D):
            return False
        if any(all(forced_zero(x, y) for y in support) for x in support):
            return False
        fibers = defaultdict(list)
        for x, y in product(support, repeat=2):
            if distance(x, y) == 2 and not forced_zero(x, y):
                fibers[mismatch(x, y)].append((x, y))
        singletons = [edges[0] for edges in fibers.values() if len(edges) == 1]
        if not singletons:
            return True
        for x, y in singletons:
            relate(x, y, 1)


def check_filter_example():
    # A rational isometry with a small determinant on its first two rows.
    # This also tests the physical form directly from its local factors.
    delta = Fraction(200, 10001)
    complement = Fraction(9999, 10001)
    three_fifths, four_fifths = Fraction(3, 5), Fraction(4, 5)
    rows = [
        (three_fifths, -four_fifths * delta),
        (four_fifths, three_fifths * delta),
        (0, complement),
    ]
    for i, j in product(range(2), repeat=2):
        assert sum(v[i] * v[j] for v in rows) == (i == j)
    u, w = 1, 27
    a = 25 * (u + w) / (24 * (1 + delta**2))
    s = (u - w) / (2 * delta)
    logical = ((a, s), (-s, -a))
    words = [word(label) for label in ("0000", "1110", "1200")]
    b = {
        (x, y): sum(row[i] * logical[i][j] * col[j] for i, j in product(range(2), repeat=2))
        for x, row in zip(words, rows)
        for y, col in zip(words, rows)
    }
    x, y, _ = words
    assert b[x, y] == u and b[y, x] == w
    d = {x: Fraction(3 if x[0] == 0 else 1) for x in words}
    c = {(x, y): v * d[x] / d[y] for (x, y), v in b.items()}

    def gram(x, y, z, v):
        return prod(
            2 * ((i, j) == (k, l)) - (i == j and k == l)
            for i, j, k, l in zip(x, y, z, v)
        )

    full = sum(c[x, y] * c[z, v] * gram(x, y, z, v) for x, y, z, v in product(words, repeat=4))
    central = sum(c[x, x] * c[y, y] * (-1)**distance(x, y) for x, y in product(words, repeat=2))
    coherent = defaultdict(Fraction)
    for (x, y), value in c.items():
        if distance(x, y) == 2:
            coherent[mismatch(x, y)] += value
    reduced = central + 8 * sum(v*v for (x, y), v in c.items() if distance(x, y) == 3)
    assert reduced < 0 < full
    assert full == reduced + 4 * sum(v*v for v in coherent.values())
    print("Condition-number-three example: negative reduced form and positive full physical form")


def check():
    domain = {
        x for x in WORDS
        if min(distance(x, A), distance(x, C)) <= 2
        and min(distance(x, B), distance(x, D)) <= 2
    }
    assert len(domain) == 12 and PIVOT <= domain
    # Translating the first pivot row to zero leaves an ordered pair of
    # disjoint weight-two directions. Check its full permutation orbit.
    def directions(x):
        return tuple(i for i, value in enumerate(x) if value)

    disjoint = {
        (x, y) for x, y in product(WORDS, repeat=2)
        if len(directions(x)) == len(directions(y)) == 2
        and set(directions(x)).isdisjoint(directions(y))
    }
    orbit = {
        (tuple(B[i] for i in ix), tuple(C[i] for i in ix))
        for ix in permutations(range(4))
    }
    assert orbit == disjoint and len(orbit) == 24

    extra = sorted(domain - PIVOT)
    survivors = set()
    for size in range(len(extra) + 1):
        for chosen in combinations(extra, size):
            support = frozenset(PIVOT.union(chosen))
            if survives(sorted(support)):
                survivors.add(support)
    expected = {
        frozenset(PIVOT),
        frozenset(PIVOT.union(map(word, ("0210", "1002")))),
        frozenset(PIVOT.union(map(word, ("2100", "2112")))),
    }
    assert survivors == expected
    counts = sorted(
        (len(s), sum(len({x[i] for x in s}) <= 2 for i in range(4)))
        for s in survivors
    )
    assert counts == [(4, 4), (6, 2), (6, 4)]
    assert sum(distance(x, y) == 3 for x, y in combinations(WORDS, 2)) == 108
    print("24 normalized pivot orientations; 256 supports; survivors (size, qubit sites):", counts)
    print("108 unordered coordinate pairs at distance three")


if __name__ == "__main__":
    check()
    check_filter_example()
