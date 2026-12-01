"""Exact Hessians and polynomial stationarity at the coordinate-pair zeros.

Run with Python 3. The word set is the ternary length-four parity code.
All coefficients are integers for the operator scaled by 16.
"""

from collections import Counter, defaultdict
from itertools import product

WORDS = [(*v, -sum(v) % 3) for v in product(range(3), repeat=3)]
INDICES = range(len(WORDS))


def distance(a, b):
    return sum(x != y for x, y in zip(WORDS[a], WORDS[b]))


def sign(a, b):
    return (-1) ** distance(a, b)


def entry(a, b, c, d):
    """Entry (ab,cd) of the scaled four-copy operator in the matching sector."""
    value = 1
    for x, y, u, v in zip(WORDS[a], WORDS[b], WORDS[c], WORDS[d]):
        value *= 2 * int(x == u and y == v) - int(x == y and u == v)
    return value


def real_kernel(matrix, positions):
    """Check a decomposition into positive singleton or PSD two-by-two blocks."""
    seen = set()
    kernel = []
    for index, row in enumerate(matrix):
        if index in seen:
            continue
        block = [j for j, coefficient in enumerate(row) if coefficient]
        if index not in block or len(block) > 2:
            raise ValueError("Unexpected connected Hessian block")
        for j in block:
            if matrix[j][j] <= 0 or any(
                value for k, value in enumerate(matrix[j]) if k not in block
            ):
                raise ValueError("Invalid isolated block")
        seen.update(block)
        if len(block) == 1:
            continue
        a, b = block
        if matrix[a][b] != matrix[b][a]:
            raise ValueError("Hessian is not symmetric")
        determinant = matrix[a][a] * matrix[b][b] - matrix[a][b] ** 2
        if determinant < 0:
            raise ValueError("Indefinite block")
        if determinant == 0:
            if matrix[a][a] != matrix[b][b] or abs(matrix[a][b]) != matrix[a][a]:
                raise ValueError("Unexpected null direction")
            kernel.append(
                {positions[a]: 1, positions[b]: -matrix[a][b] // matrix[a][a]}
            )
    return kernel


def hessian_kernel(j):
    pivot = (0, j)
    epsilon = -sign(0, j)
    positions = [
        (a, b) for a, b in product(INDICES, repeat=2) if a in pivot or b in pivot
    ]
    operator = [[entry(a, b, c, d) for c, d in positions] for a, b in positions]
    curvature = [[0] * len(positions) for _ in positions]
    for k in INDICES:
        if k in pivot:
            continue
        coefficient = sign(k, 0) + epsilon * sign(k, j)
        for i, factor in ((0, 1), (j, epsilon)):
            a, b = positions.index((k, i)), positions.index((i, k))
            curvature[a][b] = curvature[b][a] = coefficient * factor

    kernels = []
    for parity in (1, -1):  # real variables, imaginary variables
        matrix = [
            [a + parity * b for a, b in zip(row, correction)]
            for row, correction in zip(operator, curvature)
        ]
        kernels.append(real_kernel(matrix, positions))
    if kernels[0] != kernels[1]:
        raise ValueError("Real and imaginary kernels differ")
    directions = kernels[0]
    directions.remove({(0, 0): 1, (j, j): epsilon})  # scalar variation
    return directions


def check_stationary_patch(j, directions):
    pivot = (0, j)
    epsilon = -sign(0, j)
    # F(z) = [I; L D^{-1}] and G(z) = [D R]. Index zero denotes the
    # constant term. Subsequent indices label independent complex variables.
    left = [{(0, 0): 1, (j, 1): 1}]
    right = [{(0, 0): 1, (1, j): epsilon}]
    for direction in directions:
        f, g = {}, {}
        for (a, b), value in direction.items():
            if a in pivot and b not in pivot:
                g[pivot.index(a), b] = value
            elif b in pivot and a not in pivot:
                f[a, pivot.index(b)] = value * (1 if b == 0 else epsilon)
            else:
                raise ValueError("Non-scaling kernel vector outside the two strips")
        left.append(f)
        right.append(g)

    # Compute the independent holomorphic coefficients of K(FG). A sorted tuple
    # of nonzero generator indices labels the monomial, including repeated powers.
    image = defaultdict(Counter)
    for i, f in enumerate(left):
        for j_index, g in enumerate(right):
            monomial = tuple(sorted(k for k in (i, j_index) if k))
            for (row, inside), f_value in f.items():
                for (other_inside, col), g_value in g.items():
                    if inside != other_inside:
                        continue
                    for r, c in product(INDICES, repeat=2):
                        coefficient = entry(r, c, row, col)
                        if coefficient:
                            image[monomial][r, c] += f_value * g_value * coefficient

    # For each holomorphic monomial and each independent antiholomorphic
    # factor (or the constant), test both stationarity identities separately.
    for monomial, coefficient_matrix in image.items():
        for idx, (f, g) in enumerate(zip(left, right)):
            left_gradient, right_gradient = Counter(), Counter()
            for (row, col), coefficient in coefficient_matrix.items():
                for (r, k), factor in f.items():
                    if row == r:
                        left_gradient[k, col] += factor * coefficient
                for (k, c), factor in g.items():
                    if col == c:
                        right_gradient[row, k] += coefficient * factor
            if any(left_gradient.values()) or any(right_gradient.values()):
                raise ValueError(
                    f"Nonzero gradient at z^{monomial} times conjugate z_{idx}"
                )


def main():
    for d, expected, size in ((2, 5, 162), (3, 1, 108), (4, 9, 81)):
        count = sum(distance(a, b) == d for a in INDICES for b in range(a))
        if count != size:
            raise ValueError(f"Unexpected number of pairs at distance {d}")
        j = next(i for i in INDICES if distance(0, i) == d)
        directions = hessian_kernel(j)
        if len(directions) + 1 != expected:
            raise ValueError("Unexpected kernel dimension")
        check_stationary_patch(j, directions)
        print(
            f"Distance {d}: {size} pairs, complex nullity {expected}, stationarity verified."
        )


if __name__ == "__main__":
    main()
