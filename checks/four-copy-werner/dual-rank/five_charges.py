"""Check all five-charge supports and exact two-sided examples over Z[omega].

Run with Python 3.10 or later. The two-dimensional residual space in each
example embeds in the physical 27-dimensional residual space by zero padding.
"""

from collections import Counter
from itertools import combinations, product


# Pairs represent a + b*omega, where omega^2 = -1 - omega.
ZERO = (0, 0)
ONE = (1, 0)
ROOTS = (ONE, (0, 1), (-1, -1))
LABELS = tuple(product(range(3), repeat=2))


def plus(x, y):
    return (x[0] + y[0], x[1] + y[1])


def times(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def difference(x, y):
    return (x[0] - y[0], x[1] - y[1])


def rank(matrix):
    """Fraction-free elimination over the Eisenstein integer domain."""
    rows = [row[:] for row in matrix]
    pivots = 0
    for col in range(len(rows[0])):
        row = next((i for i in range(pivots, len(rows)) if rows[i][col] != ZERO), None)
        if row is None:
            continue
        rows[pivots], rows[row] = rows[row], rows[pivots]
        pivot = rows[pivots][col]
        for i in range(pivots + 1, len(rows)):
            factor = rows[i][col]
            if factor != ZERO:
                rows[i] = [difference(times(pivot, b), times(factor, a))
                           for a, b in zip(rows[pivots], rows[i])]
        pivots += 1
    return pivots


def weyl(label):
    u, v = label
    return [[ROOTS[v * j % 3] if i == (j + u) % 3 else ZERO
             for j in range(3)] for i in range(3)]


def matmul(left, right):
    return [[esum(times(a, b) for a, b in zip(row, col))
             for col in zip(*right)] for row in left]


def esum(terms):
    total = ZERO
    for z in terms:
        total = plus(total, z)
    return total


def projector_times_three(direction):
    w = weyl(direction)
    w2 = matmul(w, w)
    return [[esum((w[i][j], w2[i][j], ONE if i == j else ZERO))
             for j in range(3)] for i in range(3)]


def add_label(p, d, coefficient):
    return tuple((x + coefficient * y) % 3 for x, y in zip(p, d))


def weyl_coefficients(matrix):
    """Compute all nine coefficients by the Weyl trace formula, omitting 1/3."""
    blocks = [[[[matrix[2 * i + a][2 * j + b] for b in range(2)]
                for a in range(2)] for j in range(3)] for i in range(3)]
    coeffs = {}
    for u, v in LABELS:
        coeffs[u, v] = [[esum(times(ROOTS[-v * j % 3], blocks[(u + j) % 3][j][a][b])
                              for j in range(3)) for b in range(2)] for a in range(2)]
    return coeffs


def support_and_dimensions(matrix, coeffs):
    active = {label for label, coeff in coeffs.items() if any(z != ZERO for r in coeff for z in r)}
    col_span = [[block[a][b] for block in coeffs.values() for b in range(2)] for a in range(2)]
    row_span = [row for block in coeffs.values() for row in block]
    return active, rank(matrix), rank(col_span), rank(row_span)


def cross_example(center, line1, line2):
    """Two mutually unbiased projectors times independent, nonorthogonal dyads."""
    def direction(line):
        point = next(p for p in sorted(line) if p != center)
        return add_label(point, center, -1)

    p = matmul(weyl(center), projector_times_three(direction(line1)))
    q = matmul(weyl(center), projector_times_three(direction(line2)))
    s, r = [[1, 0], [0, 0]], [[1, 2], [1, 2]]
    return [[plus(times(p[i][j], (s[a][b], 0)), times(q[i][j], (r[a][b], 0)))
             for j, b in product(range(3), range(2))]
            for i, a in product(range(3), range(2))]


def one_line_example():
    """A rank-two 3+2 matrix with independent off-line coefficients."""
    alpha = [1, 2, 3]
    matrix = [[ZERO for _ in range(6)] for _ in range(6)]
    for j in range(3):
        ratio_times_six = (6 * alpha[(j + 1) % 3]) // alpha[j]
        assert ratio_times_six * alpha[j] == 6 * alpha[(j + 1) % 3]
        for b, y in enumerate((ONE, ROOTS[j])):
            matrix[2 * j][2 * j + b] = times((-ratio_times_six, 0), y)
            matrix[2 * ((j + 1) % 3)][2 * j + b] = times((6, 0), y)
    return matrix


def main():
    lines = {frozenset(add_label(p, d, k) for k in range(3))
             for p in LABELS for d in LABELS if d != (0, 0)}
    assert len(lines) == 12
    counts = Counter()
    for points in combinations(LABELS, 5):
        support = set(points)
        full = [line for line in lines if line <= support]
        counts[len(full)] += 1
        if len(full) == 1:
            p, q = sorted(support - full[0])
            assert add_label(p, add_label(q, p, -1), 2) not in full[0]
        elif len(full) == 2:
            (center,) = full[0] & full[1]
            matrix = cross_example(center, *full)
            coeffs = weyl_coefficients(matrix)
            assert support_and_dimensions(matrix, coeffs) == (support, 2, 2, 2)
            assert all(rank(coeffs[label]) == 1 for label in support - {center})
        else:
            raise ValueError(f'unexpected five-point pattern {points}')
    assert counts == {1: 72, 2: 54}
    matrix = one_line_example()
    coeffs = weyl_coefficients(matrix)
    support, matrix_rank, left, right = support_and_dimensions(matrix, coeffs)
    assert rank([coeffs[1, v][0] for v in (0, 1)]) == 2
    assert support == {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}
    assert (matrix_rank, left, right) == (2, 1, 2)
    print('Five-point supports: 72 with one line, 54 with two crossing lines.')
    print('All 54 crossings have exact rank-two examples with residual dimensions (2, 2).')
    print('The 3+2 example has rank two and residual dimensions (1, 2).')


if __name__ == '__main__':
    main()
