"""Exact tests for the Dicke examples and product column spectator rank criterion."""
from fractions import Fraction
from itertools import permutations, product


def added(matrix, row, column, value):
    key = (row, column)
    matrix[key] = matrix.get(key, 0) + value
    if not matrix[key]:
        del matrix[key]


def local_m_twice(matrix, site):
    """Compute twice X -> X - (partial trace X) tensor I/2 at one site."""
    out = {key: 2*val for key, val in matrix.items()}
    for (row, column), val in matrix.items():
        if row[site] == column[site]:
            for j in range(3):
                r = row[:site] + (j,) + row[site+1:]
                c = column[:site] + (j,) + column[site+1:]
                added(out, r, c, -val)
    return out


def check(n):
    probe, residual = {}, {}
    for i in range(n):
        for digit in (0, 1, 2):
            r = (0,)*i + (digit,) + (0,)*(n-1-i)
            c = (1,)*i + (digit,) + (1,)*(n-1-i)
            if digit == 2:
                added(residual, r, c, -1)
            else:
                added(probe, r, c, 1)
    direct = probe
    for i in range(n):
        direct = local_m_twice(direct, i)
    assert direct == {key: 2**n * val for key, val in residual.items()}
    # The two probe blocks occupy disjoint rows and columns; each is a line
    # with n coefficients 1. The other n blocks are singleton entries.
    zeros, ones = (0,)*n, (1,)*n
    assert len(probe) == 2*n
    assert sum(c == ones for r, c in probe) == n
    assert sum(r == zeros for r, c in probe) == n
    assert (zeros, ones) not in probe
    rows, cols = map(set, zip(*residual))
    assert len(rows) == len(cols) == len(residual) == n
    assert all(r not in rows and c not in cols for r, c in probe)
    assert sum(probe.get(k, 0) * v for k, v in residual.items()) == 0


def exact_rank(entries):
    rows = {}
    for (row, col), value in entries.items():
        rows.setdefault(row, {})[col] = Fraction(value)
    basis = {}
    for row in rows.values():
        while row:
            col = min(row)
            if col not in basis:
                basis[col] = {j: v / row[col] for j, v in row.items()}
                break
            factor = row[col]
            for j, v in basis[col].items():
                row[j] = row.get(j, 0) - factor*v
                if row[j] == 0:
                    del row[j]
    return len(basis)


def check_pure_spectator():
    words = list(product(range(3), repeat=2))
    ranks = set()
    for coefficients in product(range(2), repeat=9):
        if not any(coefficients):
            continue
        columns = {word: v for word, v in zip(words, coefficients) if v}
        matrix = {((0, 0), word): val for word, val in columns.items()}
        projected = local_m_twice(local_m_twice(matrix, 0), 1)
        rank = 2 + exact_rank(projected)
        singles = int(any((i, 0) in columns for i in (1, 2))) + int(
            any((0, j) in columns for j in (1, 2)))
        expected = 11 if (0, 0) in columns else (3, 5, 6)[singles]
        assert rank == expected
        ranks.add(rank)
    assert ranks == {3, 5, 6, 11}


def check_alternating_chains():
    n = {(0, 2), (2, 1)}
    d = {(0, 0), (1, 1)}
    h = {(0, 1), (2, 2)}
    rows = [divmod(i, 3) for i in (0, 1, 2, 7)]
    cols = [divmod(i, 3) for i in (0, 3, 5, 6)]
    for (f, g), expected_det in zip(((n,n), (d,h), (h,d)), (3,1,1)):
        physical = {(row, col[::-1]): 1 for row in f for col in g}
        four_m = local_m_twice(local_m_twice(physical, 0), 1)
        assert exact_rank(four_m) == 4
        determinant = 0
        for perm in permutations(range(4)):
            sign = (-1)**sum(perm[i] > perm[j] for i in range(4) for j in range(i+1, 4))
            value = Fraction(sign)
            for i, j in enumerate(perm):
                value *= Fraction(four_m.get((rows[i], cols[j]), 0), 2)
            determinant += value
        assert determinant == expected_det


if __name__ == '__main__':
    for n in range(2, 13):
        check(n)
    print('n=2..12: endpoint zero; squared singular values of B_n C are n,n and n copies of 1')
    check_pure_spectator()
    print('all 511 nonzero binary spectator rows give the predicted ranks 3,5,6,11')
    check_alternating_chains()
    print('three alternating-chain minors of 2M₂X have determinants 3,1,1')
