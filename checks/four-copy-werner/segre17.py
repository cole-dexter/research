"""Terracini tangent certificate for the 2 x 3 x 3 x 3 x 3 format."""

from itertools import product
from math import prod

SHAPE = (2, 3, 3, 3, 3)
PRIME = 101


def jacobian():
    seed = 1

    def draw():
        nonlocal seed
        seed = (48271 * seed) % 2147483647
        return seed % PRIME

    coordinates = list(product(*(range(dim) for dim in SHAPE)))
    result = [[] for index in coordinates]
    for summand in range(17):
        factors = [[1] + [draw() for _ in range(dim - 1)] for dim in SHAPE]
        for row, index in zip(result, coordinates):
            values = [factor[k] for factor, k in zip(factors, index)]
            row.append(prod(values) % PRIME)
            for j, dim in enumerate(SHAPE):
                others = prod(values[:j] + values[j + 1 :]) % PRIME
                row.extend(others if index[j] == k else 0 for k in range(1, dim))
    return result


def rank(matrix):
    m = [row.copy() for row in matrix]
    r = 0
    for col in range(len(m[0])):
        pivot = next((i for i in range(r, len(m)) if m[i][col]), None)
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        h = m[r]
        inv = pow(h[col], -1, PRIME)
        for i in range(r + 1, len(m)):
            factor = m[i][col] * inv % PRIME
            if factor:
                m[i][col:] = [
                    (a - factor * b) % PRIME for a, b in zip(m[i][col:], h[col:])
                ]
        r += 1
        if r == len(m):
            break
    return r


if __name__ == "__main__":
    J = jacobian()
    six = rank([row[:160] for row in J])
    seven = rank(J)
    print(f"modulus {PRIME}, 16 summands: {six}/162, 17 summands: {seven}/162")
    if six != 160 or seven != 162:
        raise SystemExit("Unexpected Jacobian rank")
