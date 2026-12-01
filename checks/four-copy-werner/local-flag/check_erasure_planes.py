"""Verify the biased code and a complete four-dimensional real compression."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product

# The entries encode a+b*sqrt(2). The kth ket's normalization contributes 1/sqrt(7).
ROWS = (
    (('0010', 2), ('0121', 1), ('0202', 1), ('1000', 2), ('2101', 1)),
    (('0001', 2), ('0100', 2), ('1012', 1), ('1210', 1), ('2020', 1)),
)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    return x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def scale(c, x):
    return c*x[0], c*x[1]


def verify_code():
    words = [word for row in ROWS for word, _ in row]
    if len(set(words)) != len(words) or min(sum(i != j for i, j in zip(a, b))
                                            for a, b in combinations(words, 2)) < 2:
        raise ArithmeticError('supports must be disjoint, with all distances at least two')
    for row in ROWS:
        for site in range(4):
            masses = [sum(weight for word, weight in row if int(word[site]) == value)
                      for value in range(3)]
            if masses != [4, 2, 1]:
                raise ArithmeticError(masses)
    left = [{tuple(map(int, word)): ((1, 0) if mass == 1 else (0, 1)) for word, mass in row}
            for row in ROWS]
    right = [{((word[0] + 1) % 3,) + word[1:]: z for word, z in row.items()} for row in left]
    return left, right


def partial_trace(ket, bra, sites):
    """Block of Tr_sites(|ket><bra|), omitting the common factor 1/7."""
    reduced = defaultdict(lambda: (0, 0))
    for x, zx in ket.items():
        for y, zy in bra.items():
            if all(x[i] == y[i] for i in sites):
                key = tuple((x[i], y[i]) for i in range(4) if i not in sites)
                reduced[key] = add(reduced[key], mul(zx, zy))
    return reduced


def dot(left, right):
    total = (0, 0)
    for key, value in left.items():
        total = add(total, mul(value, right.get(key, (0, 0))))
    return total


def main():
    left, right = verify_code()
    gram = [[(0, 0) for _ in range(4)] for _ in range(4)]
    for size in range(5):
        for sites in combinations(range(4), size):
            blocks = [partial_trace(x, y, sites) for x, y in product(left, right)]
            for r, s in product(range(4), repeat=2):
                gram[r][s] = add(gram[r][s], scale((-1)**size * 2**(4-size), dot(blocks[r], blocks[s])))
    expected = [
        [(348, 0), (0, 4), (0, -2), (38, 0)],
        [(0, 4), (312, 0), (0, 8), (0, 0)],
        [(0, -2), (0, 8), (316, 0), (0, 0)],
        [(38, 0), (0, 0), (0, 0), (338, 0)],
    ]
    if gram != expected:
        raise ArithmeticError(gram)
    # The matrix has denominator 16*49. Gershgorin and sqrt(2)<3/2
    # give a rational spectral lower bound, valid on complex vectors.
    bounds = []
    for r, row in enumerate(gram):
        widths = [abs(a) + Fraction(3, 2) * abs(b) for s, (a, b) in enumerate(row) if r != s]
        bounds.append((row[r][0] - sum(widths)) / Fraction(16 * 49))
    if min(bounds) != Fraction(3, 8):
        raise ArithmeticError(bounds)
    print('Four biased marginals are (4,2,1)/7 on both codewords.')
    print('All 16 physical compression entries checked in Z[sqrt(2)]/784; gap >= 3/8.')


if __name__ == '__main__':
    main()
