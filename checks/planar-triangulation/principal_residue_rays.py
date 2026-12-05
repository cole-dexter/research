"""Exact finite controls for the triangular residue theorem. Python standard library."""
from fractions import Fraction
from math import comb


def plus(a, b):
    return {(x + u, y + v) for x, y in a for u, v in b}


def powers(seed, last):
    points = {(0, 0)}
    for degree in range(last + 1):
        yield degree, points
        if degree < last:
            points = plus(points, seed)


def triangle(size):
    return {(x, y) for x in range(size + 1) for y in range(size + 1 - x)}


def is_boundary(x, y, size):
    return x == 0 or y == 0 or x + y == size


def basic_tau(points, size):
    return 2 * len(points) - sum(is_boundary(x, y, size) for x, y in points) - 2


def principal_example():
    # The lattice normalization puts the two nonvertices at (1/5,0), (1/7,2/7).
    length = 35
    seed = {(0, 0), (length, 0), (0, length), (7, 0), (5, 10)}
    previous = 0
    for h, points in powers(seed, 14):
        if not h:
            continue
        predicted = h * h
        for i in range(5):
            for j in range(7):
                if not i + j or i + j > h:
                    continue
                side = h - i - j
                edge_flag = int(j == 0)
                predicted += (side + 1) * (side + 2 - edge_flag)
        actual = basic_tau(points, length * h)
        assert actual == predicted
        ratio = Fraction(actual, h * h)
        assert ratio > previous
        previous = ratio


def nonprincipal_example():
    seed = {p for p in triangle(3) if is_boundary(*p, 3)}
    for h, points in powers(seed, 12):
        if h < 2:
            continue
        assert points == triangle(3*h)
        under_test = sum(x % 3 == 1 and y % 3 == 1 for x, y in points)
        assert under_test == comb(h+1, 2)
        assert Fraction(2 * under_test, h*h) == 1 + Fraction(1, h)
        assert basic_tau(points, 3*h) == 9*h*h

    five = {(0, 0), (1, 0), (2, 7), (1, 1), (1, 3)}
    counts = [len(points) for h, points in powers(five, 5)]
    assert counts == [1, 5, 15, 33, 59, 92]
    assert counts[5] - 3*counts[4] + 3*counts[3] - counts[2] == -1


def pentagon_hilbert():
    vertices = [(0, 0), (3, 0), (3, 1), (1, 3), (0, 2)]
    edges = list(zip(vertices, vertices[1:] + vertices[:1]))

    def edge_slacks(x, y, scale):
        return [(v - u) * (y - scale*b) - (w - b) * (x - scale*u)
                for (u, b), (v, w) in edges]

    def product(p, q):
        result = [0] * (len(p) + len(q) - 1)
        for j, a in enumerate(p):
            for k, b in enumerate(q):
                result[j+k] += a*b
        return result

    base = {(x, y) for x in range(4) for y in range(4)
            if min(edge_slacks(x, y, 1)) >= 0}
    seed = {(35*x, 35*y) for x, y in base} | {(7, 0), (5, 10)}
    # Base polygon: normalized area 13, boundary count 9, interior count 3.
    ring = product(product([1, 9, 3], [1] * 5), [1] * 7)
    bottom = product([1, 2], [1] * 5)
    # Other four edge numerators: [1], [1,1], [1], [1,1].
    boundary = bottom.copy()
    boundary[0] += 4 - 5 + 1
    boundary[1] += 2 + 5 - 2
    boundary[2] += 1
    combined = [2*a for a in ring]
    for j, a in enumerate(boundary):
        combined[j] -= a
        combined[j+1] += a
    assert combined[0] == 1 and combined[3] >= 1
    assert combined[2] >= combined[1] and min(combined) >= 0

    previous = 0
    for h, points in powers(seed, 9):
        if not h:
            continue
        count = sum(ring[j] * comb(h-j+2, 2)
                    for j in range(min(h+1, len(ring))))
        assert count == len(points)
        interior_count = sum(min(edge_slacks(x, y, 35*h)) > 0 for x, y in points)
        weighted = sum(combined[j] * comb(h-j+2, 2)
                       for j in range(min(h+1, len(combined))))
        assert weighted == len(points) + interior_count
        ratio = Fraction(weighted-2, h*h)
        assert ratio > previous
        previous = ratio


def mixed_surplus():
    a = triangle(1)
    b = triangle(2) - {(1, 1)}
    for h, points in powers(a, 9):
        if h:
            result = plus(points, b)
            assert result == triangle(h+2)
            numerator = basic_tau(result, h+2) - basic_tau(points, h) - basic_tau(b, 2)
            assert Fraction(numerator, h) == 4 + Fraction(1, h)


if __name__ == "__main__":
    principal_example()
    nonprincipal_example()
    mixed_surplus()
    pentagon_hilbert()
    print("Principal residues, both nonprincipal examples, pentagon and mixed surplus passed.")
