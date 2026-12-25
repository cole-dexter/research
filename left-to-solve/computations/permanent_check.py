"""Exact finite checks for cauchy-permanent.md. Run with Python 3.9+ and no packages.

The examples check the two polynomial identities used in the irreducibility
proof, the determinant formula and interpolation. The proof is in the note.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod


def row(nodes, omitted, center, m):
    """Coefficients of the product of (center + x - w)^m, omitting one node."""
    c = [1]
    for w in nodes:
        if w != omitted:
            for _ in range(m):
                c = [(center - w) * a + b for a, b in zip(c + [0], [0] + c)]
    return c


def numerator(nodes, m, centers, fixed, degree):
    """Expand the free rows of Q_m about centers up to total degree."""
    terms = defaultdict(int)
    r = len(centers)
    for p in permutations(nodes):
        scale = prod((z - w)**m for z, a in zip(fixed, p[r:]) for w in nodes if w != a)
        if scale:
            rows = [row(nodes, a, z, m) for a, z in zip(p, centers)]
            for e in product(*(range(len(c)) for c in rows)):
                if sum(e) <= degree:
                    terms[e] += scale * prod(c[j] for c, j in zip(rows, e))
    return {e: v for e, v in terms.items() if v}


def check_collisions(nodes, m):
    for a in nodes:
        rest = tuple(b for b in nodes if b != a)
        q = numerator(nodes, m, (a, a, a), rest[2:], 2*m)
        c = q[(m, m, 0)]
        assert q == {(m, m, 0): c, (m, 0, m): c, (0, m, m): c}
        if a == min(nodes) and len(nodes) > 3:
            # Keep all other rows away from every node so all permutations contribute.
            q = numerator(nodes, m, (a, a, a), tuple(-b for b in rest[2:]), 2*m)
            c = q[(m, m, 0)]
            assert q == {(m, m, 0): c, (m, 0, m): c, (0, m, m): c}
        q = numerator(nodes, m, (0,), rest, m*len(rest))
        scale = prod((b - w)**m for b in rest for w in nodes if w != b)
        assert q == {(i,): scale*v for i, v in enumerate(row(nodes, a, 0, m)) if v}


def determinant(nodes):
    """Gaussian elimination on the skew Cauchy matrix, including the empty case."""
    rows = [[Fraction(1, x - y) if x != y else Fraction(0) for y in nodes] for x in nodes]
    result = 1
    for i in range(len(nodes)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            result = -result
        result *= rows[i][i]
        for j in range(i+1, len(rows)):
            t = rows[j][i] / rows[i][i]
            rows[j] = [a - t*b for a, b in zip(rows[j], rows[i])]
    return result


def formula(z, w):
    assert len(set(z + w)) == len(z + w)
    return sum((-1)**(k//2) * determinant(s) *
               determinant(tuple(x for x in z + w if x not in s))
               for k in range(0, len(z)+1, 2) for s in combinations(z, k))


def direct(z, w):
    return sum(prod(Fraction(1, (x-y)**2) for x, y in zip(z, p)) for p in permutations(w))


def repeated(z, w):
    """Interpolate the cleared numerator at zero from samples 1 through d+1."""
    n = len(z)
    size = 2*n*(n-1) + 1
    def scale(x, y):
        return prod((a-b)**2 for a in x for b in y)

    total = Fraction(0)
    for k in range(1, size+1):
        x = tuple(a + i*k for i, a in enumerate(z, 1))
        y = tuple(b + j*k for j, b in enumerate(w, n+1))
        total += (-1)**(k+1) * comb(size, k) * scale(x, y) * formula(x, y)
    return total / scale(z, w)


if __name__ == '__main__':
    for n in range(1, 7):
        z = tuple(i**2 + 1 for i in range(n))
        w = tuple(-3*i - 1 for i in range(n))
        assert formula(z, w) == direct(z, w)
        if 3 <= n <= 5:
            for m in range(1, 5):
                check_collisions(z, m)
        if 2 <= n <= 4:
            x, y = (0,)*n, tuple(8 + i//2 for i in range(n))
            assert repeated(x, y) == direct(x, y)
    print('Exact collision, specialization, determinant and interpolation checks passed.')
