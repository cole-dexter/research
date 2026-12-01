"""Replay the charged maximizer over the exact ring of Eisenstein integers."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

SITES = tuple(range(4))
# Each pair (a,b) denotes a + b*omega, where omega^2 + omega + 1 = 0.
ROOTS = ((1, 0), (0, 1), (-1, -1))


def scaled(scalar, value):
    a, b = value
    return scalar * a, scalar * b


def squared_norm(value):
    a, b = value
    return a * a - a * b + b * b


def add_entry(matrix, key, value):
    a, b = matrix.get(key, (0, 0))
    updated = (a + value[0], b + value[1])
    if updated == (0, 0):
        matrix.pop(key, None)
    else:
        matrix[key] = updated


def source(first_site):
    """Three times the physical input, with a projection on the first site."""
    return {
        ((a, j, j, j), (a, k, k, k)): ROOTS[-k % 3]
        for a, j, k in product(first_site, range(3), range(3))
    }


def expectation_and_dual(matrix):
    """Compute q(matrix) and 16*(I-H^tensor4) matrix by partial traces."""
    dual = {}
    energy = 16 * sum(map(squared_norm, matrix.values()))
    for size in range(1, 5):
        coefficient = (-1) ** size * 2 ** (4 - size)
        for sites in combinations(SITES, size):
            kept = [j for j in SITES if j not in sites]
            trace = {}
            for (row, col), value in matrix.items():
                if all(row[j] == col[j] for j in sites):
                    key = tuple(row[j] for j in kept), tuple(col[j] for j in kept)
                    add_entry(trace, key, value)
            energy += coefficient * sum(map(squared_norm, trace.values()))
            for (row, col), value in trace.items():
                for word in product(range(3), repeat=size):
                    left = [0] * 4
                    right = [0] * 4
                    for k, j in enumerate(kept):
                        left[j], right[j] = row[k], col[k]
                    for k, j in enumerate(sites):
                        left[j] = right[j] = word[k]
                    add_entry(dual, (tuple(left), tuple(right)), scaled(-coefficient, value))
    return Fraction(energy, 16), dual


def verify():
    probe = source(range(3))
    energy, dual = expectation_and_dual(probe)
    assert energy == Fraction(-81, 8)
    expected = {}
    for a in range(3):
        for j, k in product(range(3), repeat=2):
            key = (a, j, j, j), (a, k, k, k)
            expected[key] = scaled(24 - 6 * (j == k), ROOTS[-k % 3])
        for word in product(range(3), repeat=3):
            counts = Counter(word)
            if len(counts) == 2:
                single = next(j for j, count in counts.items() if count == 1)
                position = (a,) + word
                expected[position, position] = scaled(2, ROOTS[-single % 3])
    assert dual == expected
    denominator = (sum(map(squared_norm, probe.values())) - energy) / 9
    assert denominator == Fraction(33, 8)
    assert 2 * Fraction(11, 8) ** 2 / denominator == Fraction(11, 12)
    assert expectation_and_dual(source(range(2)))[0] == 0
    print("Charged example: dual score 11/12 and rank-two truncation energy zero.")


if __name__ == "__main__":
    verify()
