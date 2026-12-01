"""Exact certificate for the signed 1+2 flag with three SU(2)-equivariant filters.

Python standard library only. Symbols 1,2 form the spin doublet; 0 is invariant.
H stores 16 times the physical form. No floating point or SDP solver is used.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product


def word(index_value):
    result = [0, 0, 0]
    for index, value in index_value:
        result[index] = value
    return tuple(result)


def singlet(pair, extra=()):
    i, j = pair
    return {
        word([(i, 1), (j, 2), *extra]): 1,
        word([(i, 2), (j, 1), *extra]): -1,
    }


def intertwiner_basis():
    maps = [({(0, 0, 0): 1}, {}, {})]
    maps.extend((singlet(pair), {}, {}) for pair in combinations(range(3), 2))
    for site in range(3):
        maps.append(({}, {word([(site, 1)]): 1}, {word([(site, 2)]): 1}))
    for pair in [(0, 1), (0, 2)]:
        free = 3 - sum(pair)
        maps.append(({}, singlet(pair, [(free, 1)]), singlet(pair, [(free, 2)])))
    return maps


MAPS = intertwiner_basis()
PAIRS = tuple(product(range(9), repeat=2))
WEIGHTS = {(1, 2): 2, (1, 3): 4, (2, 3): 4, (4, 5): 5,
           (4, 6): 5, (5, 6): 6, (5, 7): 6, (6, 8): 6}


@cache
def werner(x, y, z, w):
    value = 1
    for a, b, c, d in zip(x, y, z, w):
        value *= 2 * (a == c and b == d) - (a == d and b == c)
    return value


@cache
def entry(i, j, k, ell, a, b, c, d):
    return sum(werner(x,y,z,w)*vx*vy*vz*vw
               for x, vx in MAPS[i][a].items() for y, vy in MAPS[j][b].items()
               for z, vz in MAPS[k][c].items() for w, vw in MAPS[ell][d].items())


def flag(i, j, k, ell):
    return sum(2*((a==0)==(b==0))*entry(i,j,k,ell,a,b,a,b)
               -entry(i,j,k,ell,a,b,b,a) for a,b in product(range(3),repeat=2))


def antisymmetric_part(i, j, k, ell):
    if i == j or set((i,j)) != set((k,ell)):
        return 0
    return WEIGHTS.get(tuple(sorted((i,j))), 0) * (1 if i == k else -1)


def gram_inertia(matrix):
    """Exact positive diagonal elimination, checking the residual zero block."""
    a = [list(map(Fraction, row)) for row in matrix]
    rank = 0
    while a:
        if any(a[i][i] < 0 for i in range(len(a))):
            raise ArithmeticError('negative pivot')
        p = next((i for i in range(len(a)) if a[i][i] > 0), None)
        if p is None:
            if any(any(row) for row in a):
                raise ArithmeticError('zero diagonal with a nonzero off-diagonal')
            break
        keep = [i for i in range(len(a)) if i != p]
        a = [[a[i][j] - a[i][p]*a[p][j]/a[p][p] for j in keep] for i in keep]
        rank += 1
    return rank, len(a)


def check():
    # Q=(H-P)^Gamma, transposing the second multiplicity factor.
    q = {(i,j,k,l): flag(i,l,k,j)-antisymmetric_part(i,l,k,j)
         for (i,j),(k,l) in product(PAIRS,repeat=2)}
    if any(v != q[k,l,i,j] for (i,j,k,l),v in q.items()):
        raise ArithmeticError('non-symmetric Gram matrix')
    if (flag(0,4,0,4),flag(4,0,4,0),flag(0,4,4,0)) != (0,0,2):
        raise ArithmeticError('direct flag obstruction mismatch')
    # Extract literal connected components. This also checks zero off-blocks.
    unseen = set(PAIRS)
    counts = Counter()
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        component, stack = [root], [root]
        while stack:
            p = stack.pop()
            adjacent = {r for r in unseen if q[*p,*r]}
            unseen -= adjacent
            component.extend(sorted(adjacent))
            stack.extend(adjacent)
        matrix = [[q[*p,*r] for r in component] for p in component]
        counts[gram_inertia(matrix)] += 1
    positive = sum(a * n for (a,b),n in counts.items())
    zeros = sum(b * n for (a,b),n in counts.items())
    print(f'81-dimensional Q is positive semidefinite: rank {positive}, nullity {zeros}.')
    print(f'Positive P is a sum of {len(WEIGHTS)} integer-weighted squared antisymmetric vectors.')
    print('The original H has principal block [[0,2],[2,0]].')
    print('Gram blocks by (rank, nullity):', sorted(counts.items()))


if __name__ == '__main__':
    check()
