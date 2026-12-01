"""Verify an integral subspace certificate for the four-qutrit parity code."""

from collections import defaultdict
from hashlib import sha256
from itertools import combinations, product


PRIME = 101


def modular_determinant(matrix):
    """Eliminate in F_101 using row swaps, preserving the determinant."""
    rows = [[entry % PRIME for entry in row] for row in matrix]
    size = len(rows)
    if any(len(row) != size for row in rows):
        raise ValueError("expected square matrix")
    determinant = 1
    for col in range(size):
        pivot = next((r for r in range(col, size) if rows[r][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            determinant = -determinant
        leading = rows[col][col]
        determinant = determinant * leading % PRIME
        inverse = pow(leading, -1, PRIME)
        for r in range(col + 1, size):
            coefficient = rows[r][col] * inverse % PRIME
            if coefficient:
                for j in range(col + 1, size):
                    rows[r][j] = (rows[r][j] - coefficient * rows[col][j]) % PRIME
                rows[r][col] = 0
    return determinant


def main():
    words = [x for x in product(range(3), repeat=4) if sum(x) % 3 == 0]
    direction = (1, 1, 2, 2)
    lines = {frozenset(tuple((i + t * j) % 3 for i, j in zip(x, direction))
                       for t in range(3)) for x in words}
    if len(lines) != 9 or set.union(*(set(line) for line in lines)) != set(words):
        raise ArithmeticError("line partition")
    for line in lines:
        if len(line) != 3 or any(any(a == b for a, b in zip(x, y))
                                 for x, y in combinations(line, 2)):
            raise ArithmeticError("distance-four line")
    fibres = defaultdict(list)
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            mismatch = tuple((k, a, b) for k, (a, b) in enumerate(zip(x, y)) if a != b)
            if len(mismatch) == 2:
                fibres[mismatch].append((i, j))
    if len(fibres) != 108 or any(len(entries) != 3 for entries in fibres.values()):
        raise ArithmeticError("unexpected kernel dimension")

    # SHA-256 fixes a small integer matrix without a random-number dependency.
    for nrows, expected in ((8, 74), (9, 82)):
        equations = [[int.from_bytes(sha256(bytes((i, j))).digest()[:2], "big") % PRIME
                      for j in range(len(words))] for i in range(nrows)]
        size = nrows * len(words)
        image = [[0] * size for _ in range(size)]
        for t, entries in enumerate(fibres.values()):
            x0, y0 = entries[2]
            for index, (x, y) in enumerate(entries[:2]):
                for i, equation in enumerate(equations):
                    image[nrows * y + i][2 * t + index] += equation[x]
                    image[nrows * y0 + i][2 * t + index] -= equation[x0]
        if nrows == 9:
            for j in range(len(words)):
                for i, equation in enumerate(equations):
                    image[nrows * j + i][2 * len(fibres) + j] = equation[j]
        residue = modular_determinant(image)
        if residue != expected:
            raise ArithmeticError(f"determinant residue {residue}, expected {expected}")
        print(f"{size} x {size} lift determinant = {residue} mod {PRIME}")


if __name__ == "__main__":
    main()
