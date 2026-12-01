"""Exact sanity checks of the two Weyr-equality models and rank-five examples."""
from fractions import Fraction
from itertools import product


def reduce_rows(rows):
    basis = {}
    for row in rows:
        row = {key: Fraction(value) for key, value in row.items() if value}
        while row:
            pivot = min(row)
            value = row[pivot]
            if pivot not in basis:
                basis[pivot] = {j: v / value for j, v in row.items()}
                break
            for j, v in basis[pivot].items():
                row[j] = row.get(j, 0) - value*v
                if row[j] == 0:
                    del row[j]
    return basis


def kernel(basis, dimension):
    for free in set(range(dimension)) - basis.keys():
        vector = {free: Fraction(1)}
        for pivot in sorted(basis, reverse=True):
            value = -sum(v * vector.get(j, 0) for j, v in basis[pivot].items()
                         if j != pivot)
            if value:
                vector[pivot] = value
        yield vector


def check_core(dimension, right):
    # The core is E[0,right] tensor I - I tensor E[0,right].
    states = list(product(range(dimension), repeat=2))
    columns = []
    for a, b in states:
        col = {}
        if a == right:
            col[b] = 1
        if b == right:
            row = a * dimension
            col[row] = col.get(row, 0) - 1
        columns.append(col)
    basis = reduce_rows(columns)
    assert len(basis) == 2*dimension - 2
    assert sum(col.get(i, 0) for i, col in enumerate(columns)) == 0
    # Compute the entire space of U tensor I + I tensor V whose range
    # is contained in that of the core, independently of the normal-form proof.
    equations = []
    for cov in kernel(basis, dimension**2):
        for a, b in states:
            equation = {}
            for (i, j), coeff in ((states[t], v) for t, v in cov.items()):
                if j == b:
                    equation[i*dimension + a] = coeff
                if i == a:
                    equation[dimension**2 + j*dimension + b] = coeff
            equations.append(equation)
    # Two free parameters are the core and the scalar opposite-shift gauge.
    assert 2*dimension**2 - len(reduce_rows(equations)) == 2


def check_rank_five(sites):
    rows = {}
    for i in range(3):
        output = (i, 0) + (0,)*(sites-2)
        rows.setdefault(output, {})[output] = 1
        output = (0, i) + (0,)*(sites-2)
        source = (0, i) + (1,)*(sites-2)
        rows.setdefault(output, {})[source] = 1
    assert len(reduce_rows(rows.values())) == 5
    # Individual product words in the row/column supports rule out every
    # nonempty spectator block by varying a coordinate within that block.
    assert len(rows) == 5
    for site in (0, 1):
        assert {word[site] for word in rows} == {0, 1, 2}
    left_word = (1, 0) + (0,)*(sites-2)
    right_word = (0, 1) + (0,)*(sites-2)
    src1, = rows[left_word]
    src2, = rows[right_word]
    assert all(src1[k] != src2[k] for k in range(2, sites))


if __name__ == '__main__':
    for dimension in range(3, 9):
        for right in (0, 1):
            check_core(dimension, right)
    for sites in range(3, 21):
        check_rank_five(sites)
    print('both cores have rank 2d-2, trace zero and one-dimensional range rigidity for d=3..8')
    print('rank-five examples with no nonempty two-sided spectator checked for n=3..20')
