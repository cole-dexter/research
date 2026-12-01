"""Exact ancilla swap/PPT obstruction and a pair-traceless equal-singular example."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def check_relaxation():
    # Each entry is the overlap for any particular k-element subset, not its sum.
    moment = [(F(1), F(5, 12), F(1, 4), 0, 0), (F(1, 2), F(1, 3), 0, 0, 0)]
    expected_swap = [(F(3, 16), F(3, 8), F(3, 16), 0, 0),
                     (F(7, 96), F(1, 12), 0, F(1, 24), F(5, 96))]
    expected_bell = [(F(7, 12), 0, F(1, 6), 0, 0),
                     (F(1, 36), F(2, 9), 0, 0, 0)]
    swap, bell = [], []
    for qsign in (1, -1):
        row = []
        for j in range(5):
            signs = [-1] * j + [1] * (4 - j)
            total = sum(qsign**b * prod(s**k for s, k in zip(signs, mask)) * moment[b][sum(mask)]
                        for b in range(2) for mask in product(range(2), repeat=4))
            row.append(F(comb(4, j), 32) * total)
        swap.append(tuple(row))
    for flag in range(2):
        row = []
        for j in range(5):
            total = sum(F((-1)**(b - flag + k - j) * comb(4-j, k-j), 2**b * 3**k) * moment[b][k]
                        for b in range(flag, 2) for k in range(j, 5))
            row.append(comb(4, j) * total)
        bell.append(tuple(row))
    if swap != expected_swap or bell != expected_bell:
        raise ArithmeticError((swap, bell))
    for table in (swap, bell):
        if min(map(min, table)) < 0 or sum(map(sum, table)) != 1:
            raise ArithmeticError(table)
    if any(bell[1][2:]) or 4 * moment[1][1] != F(4, 3):
        raise ArithmeticError(moment)
    print('Swap and Bell probabilities both sum to 1 with nonnegative entries; overlap sum 4/3.')


# Coefficients r+s*omega with omega^2+omega+1=0.
ROOT = ((1, 0), (0, 1), (-1, -1))


def conjugate(z):
    return (z[0] - z[1], -z[1])


def multiply(z, w):
    return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0] - z[1]*w[1])


def reduced(state, keep):
    """Partial trace of an unnormalized 18-term pure state."""
    result = defaultdict(lambda: (0, 0))
    for x, left in state.items():
        for y, right in state.items():
            if any(x[i] != y[i] for i in range(5) if i not in keep):
                continue
            row = tuple(x[i] for i in keep)
            col = tuple(y[i] for i in keep)
            old = result[row, col]
            delta = multiply(left, conjugate(right))
            result[row, col] = (old[0] + delta[0], old[1] + delta[1])
    return {key: value for key, value in result.items() if value != (0, 0)}


def overlap(rho, sigma):
    terms = [multiply(conjugate(z), sigma.get(key, (0, 0))) for key, z in rho.items()]
    if sum(z[1] for z in terms) != 0:
        raise ArithmeticError('non-real overlap')
    return F(sum(z[0] for z in terms), 18**2)


def check_example():
    a, b = {}, {}
    for x, y in product(range(3), repeat=2):
        word = (x, y, (x+y) % 3, (x-y) % 3)
        a[(0,) + word] = ROOT[0]
        a[(1,) + word] = ROOT[x]
        b[(0,) + word] = ROOT[y]
        phase = ROOT[(x+y) % 3]
        b[(1,) + word] = (-phase[0], -phase[1])
    physical = range(1, 5)
    for single in physical:
        rho, sigma = (reduced(state, (single,)) for state in (a, b))
        if rho != sigma or overlap(rho, rho) != F(1, 3):
            raise ArithmeticError(single)
    for pair in combinations(physical, 2):
        rho, sigma = (reduced(state, pair) for state in (a, b))
        if rho != sigma or overlap(rho, rho) != F(1, 9):
            raise ArithmeticError(pair)
        rho, sigma = (reduced(state, (0,) + pair) for state in (a, b))
        if overlap(rho, sigma) != 0:
            raise ArithmeticError(pair)
    actual = [overlap(reduced(a, (0, i)), reduced(b, (0, i))) for i in physical]
    if actual != [0, F(1, 6), F(1, 6), F(1, 6)]:
        raise ArithmeticError(actual)
    for state in (a, b):
        aux = reduced(state, (0,))
        if overlap(aux, aux) != F(1, 2):
            raise ArithmeticError(aux)
    print('Qutrit example has all six pair slices zero; the four overlaps sum to 1/2.')


if __name__ == '__main__':
    check_relaxation()
    check_example()
