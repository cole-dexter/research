"""Check all real and imaginary Hessian entries as degree-four polynomial identities."""

from collections import Counter
from itertools import combinations_with_replacement, product

WORDS = tuple(product(range(3), repeat=4))
ZERO = (0, 0, 0)
CORE = {word for word in WORDS if word[0] < 2 and word[1:] == ZERO}
TANGENT = tuple((row, col) for row in WORDS for col in WORDS if row in CORE or col in CORE)


def local_moments(left, right):
    """Give powers of (1-t), -t and 1 in the matrix associated to R_t^tensor4."""
    diagonal, distinct = 0, 0
    for i, j, k, l in zip(*left, *right):
        if i == j and k == l:
            if i == k:
                diagonal += 1
            else:
                distinct += 1
        elif i != k or j != l:
            return None
    return diagonal, distinct


def label(position):
    row, col = position
    word = col[1:] if row in CORE else row[1:]
    kind = 'A' if row in CORE and col in CORE else ('B' if row in CORE else 'D')
    return word, kind, row[0], col[0]


def evaluate_moments(powers, num, den):
    if powers is None:
        return 0
    same, changed = powers
    return (den - num)**same * (-num)**changed * den**(4 - same - changed)


def predicted(left, right, num, den, sign):
    word, kind, i, j = left
    other, second_kind, k, l = right
    if word != other:
        return 0
    weight = sum(symbol != 0 for symbol in word)
    reversed_corner = kind != second_kind and {kind, second_kind} == {'B', 'D'} and (i, j) == (l, k)
    if weight == 0:
        value = 2 * int(left == right) - int(kind == second_kind == 'A' and i == j and k == l)
        value -= 2 * sign * int(reversed_corner)
        return num * (den - num)**3 * value
    spectator = (den - num)**(3 - weight)
    full_spectator = spectator * den**(weight + 1)
    benchmark = (den - 2 * num) * (den - num)**3
    value = (full_spectator - benchmark) * int(left == right)
    if kind == second_kind and i == j and k == l:
        value -= num * spectator * den**weight
    if reversed_corner:
        outside_column = j if kind == 'B' else i
        active = den - 2 * num if outside_column < 2 else -2 * num
        value += sign * spectator * (-num)**weight * active
    return value


def main():
    # Five distinct values certify polynomials of degree at most four.
    parameters = [(1, 5), (1, 3), (2, 5), (49, 100), (1, 2)]
    values = Counter()
    labels = {entry: label(entry) for entry in TANGENT}
    for num, den in parameters:
        g = (den - 2 * num) * (den - num)**3
        residual = {
            word: sum(evaluate_moments(local_moments((word, word), (v, v)), num, den) for v in CORE)
            for word in WORDS if word not in CORE
        }
        for left, right in combinations_with_replacement(TANGENT, 2):
            linear = evaluate_moments(local_moments(left, right), num, den) - g * int(left == right)
            corner = 0
            if left == (right[1], right[0]):
                if left[0] in CORE and left[1] not in CORE:
                    corner = residual[left[1]]
                elif left[1] in CORE and left[0] not in CORE:
                    corner = residual[left[0]]
            for sign in (1, -1):  # real and imaginary tangent blocks
                if linear + sign * corner != predicted(labels[left], labels[right], num, den, sign):
                    raise ArithmeticError((num, den, left, right, sign))
                values[num, den] += 1
    if len(TANGENT) != 320 or set(values.values()) != {102720}:
        raise ArithmeticError(values)
    print(f"{sum(values.values())} integer entries agree; all degree-four Hessian identities verified")


if __name__ == '__main__':
    main()
