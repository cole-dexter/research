"""Exact checks for the two examples in the collective-line obstruction note."""

from fractions import Fraction
from itertools import combinations, product

TRITS = range(3)
SITES = range(4)
HALF = Fraction(1, 2)


def endpoint(matrix):
    """Evaluate the 16 partial-trace terms of q_4 on a sparse real matrix."""
    total = Fraction(0)
    for size in range(5):
        for removed in combinations(SITES, size):
            keep = tuple(i for i in SITES if i not in removed)
            partial = {}
            for (row, col), value in matrix.items():
                if all(row[i] == col[i] for i in removed):
                    entry = (tuple(row[i] for i in keep), tuple(col[i] for i in keep))
                    partial[entry] = partial.get(entry, 0) + value
            total += (-HALF) ** size * sum(value ** 2 for value in partial.values())
    return total


def local_frame_example():
    words = [
        (0, 0, 0, 0), (1, 1, 0, 0), (0, 1, 1, 0),
        (1, 0, 1, 0), (0, 2, 2, 1), (2, 2, 2, 2),
    ]
    amplitudes = {word: 2 ** i for i, word in enumerate(words)}
    squared_norm = sum(value ** 2 for value in amplitudes.values())
    for left, right in combinations(words, 2):
        assert sum(x != y for x, y in zip(left, right)) >= 2
    for site in SITES:
        diagonal = [
            sum(value ** 2 for word, value in amplitudes.items() if word[site] == symbol)
            for symbol in TRITS
        ]
        assert min(diagonal) > 0 and len(set(diagonal)) == 3
    for slopes in product((1, 2), repeat=4):
        charges = {sum(a * x for a, x in zip(slopes, word)) % 3 for word in words}
        assert len(charges) > 1

    extra = (0, 0, 0, 1)
    assert extra not in words
    matrix = {
        (row, col): Fraction(a * b, squared_norm)
        for row, a in amplitudes.items() for col, b in amplitudes.items()
    }
    matrix[extra, extra] = HALF
    assert sum(value ** 2 for value in matrix.values()) == Fraction(5, 4)
    return endpoint(matrix) / Fraction(5, 4)


def physical_position(decoded):
    t, x, y, z = decoded
    return ((t + x) % 3, (t + y) % 3, (t + z) % 3, (t - x - y - z) % 3)


def bell_profile_example():
    # Bell projector on (L,R1), rank-two projector on R2 and |0><0| on R3.
    matrix = {
        ((t, t, k, 0), (s, s, k, 0)): Fraction(1, 3)
        for t, s, k in product(TRITS, TRITS, range(2))
    }
    squared_norm = sum(value ** 2 for value in matrix.values())
    assert squared_norm == 2
    displacements = tuple(product(TRITS, repeat=4))
    separator = total_weight = Fraction(0)
    for shift in displacements:
        support = [
            (col, value) for (row, col), value in matrix.items()
            if all((r - c) % 3 == d for r, c, d in zip(row, col, shift))
        ]
        if not support:
            continue
        for clock in displacements:
            counts = [Fraction(0)] * 3
            for word, value in support:
                exponent = -sum(a * b for a, b in zip(clock, word)) % 3
                counts[exponent] += value
            # The unnormalized Fourier coefficient is a+b*omega.
            a, b = counts[0] - counts[2], counts[1] - counts[2]
            weight = (a * a - a * b + b * b) / 81
            total_weight += weight
            paired = shift[0] == shift[1] and (clock[0] + clock[1]) % 3 == 0
            separator += weight * (1 - 3 * HALF * paired)
    assert total_weight == squared_norm and separator / squared_norm == -HALF
    physical_matrix = {
        (physical_position(row), physical_position(col)): value
        for (row, col), value in matrix.items()
    }
    return endpoint(physical_matrix) / squared_norm


def main():
    frame_energy = local_frame_example()
    profile_energy = bell_profile_example()
    assert frame_energy == Fraction(37853369, 149058000)
    assert profile_energy == Fraction(1, 3)
    print(f"Local-frame example: 16 nonconstant charge functions; Werner value {frame_energy}")
    print(f"Bell-profile example: separator -1/2; Werner value {profile_energy}")
    # |a+b*omega+c*omega^2|^2 = a^2+b^2+c^2-ab-bc-ca.
    corners = product((-HALF, Fraction(1)), repeat=3)
    max_squared = max(
        (a*a + b*b + c*c - a*b - b*c - c*a) / 9 for a, b, c in corners
    )
    assert max_squared == Fraction(1, 4)
    print("Maximum squared cross-block multiplier on the eight corners: 1/4")


if __name__ == "__main__":
    main()
