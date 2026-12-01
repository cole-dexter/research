"""Exact three-site spectator tangent Gram matrices at two four-copy zeros."""
from fractions import Fraction
from itertools import product
from math import prod

WORDS = tuple(product(range(3), repeat=3))
ZERO = (0, 0, 0)
ONE = (1, 1, 1)


def matrix_unit_pair(i, j, k, l):
    """The (ij,kl) entry of 8*H_3 in the real matrix-unit basis."""
    return prod(2*int(a == c and b == d) - int(a == b and c == d)
                for a, b, c, d in zip(i, j, k, l))


def pairing(left, right):
    return sum(x*y*matrix_unit_pair(i, j, k, l)
               for (i, j), x in left.items() for (k, l), y in right.items())


def compression(x, y):
    # A basis of {a*y^*+x*b^*}; omit one column generator from the single
    # dependence expressing x*y^* in the two sets of generators.
    first = next(iter(y))
    basis = [{(i, j): v for j, v in y.items()} for i in WORDS]
    basis += [{(i, j): u for i, u in x.items()} for j in WORDS if j != first]
    return [[Fraction(pairing(v, w)) for w in basis] for v in basis]


def psd_rank(matrix):
    a = [row[:] for row in matrix]
    rank = 0
    for j, row in enumerate(a):
        pivot = row[j]
        if pivot < 0 or (pivot == 0 and any(row[j:])):
            raise ValueError('Gram matrix is not positive semidefinite')
        if pivot:
            rank += 1
            for i in range(j+1, len(a)):
                factor = a[i][j]/pivot
                if factor:
                    for k in range(j+1, len(a)):
                        a[i][k] -= factor*row[k]
    return rank


def main():
    g = compression({ZERO: 1}, {ZERO: 1})
    assert len(g) == 53 and all(g[i][j] == 0 for i in range(53) for j in range(i))
    assert min(g[i][i] for i in range(53)) == 1 and psd_rank(g) == 53
    x = {word: 1 for word in product(range(2), repeat=3) if sum(word) == 1}
    y = {word: 1 for word in product(range(2), repeat=3) if sum(word) == 2}
    dicke_zero = {(ZERO, j): 1 for j in y} | {(i, ONE): 1 for i in x}
    assert pairing(dicke_zero, dicke_zero) == 0
    g = compression(x, y)
    rank = psd_rank(g)
    assert rank == 46
    print('Product spectators: dimension 53, rank 53, least eigenvalue of 8*H_3 is 1 on T.')
    print(f'Dicke spectators: dimension 53, rank {rank}, kernel dimension {53-rank}.')
    print(f'Physical Hessian nullities: 110 and {110+6*(53-rank)}.')


if __name__ == '__main__':
    main()
