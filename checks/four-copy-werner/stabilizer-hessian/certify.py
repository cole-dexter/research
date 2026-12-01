"""Exact Hessians of four-qutrit factor zeros in a shared stabilizer basis.

NumPy only supplies bounded integer Fourier counts and indexing. Exact
positivity uses unbounded Python integers over the Eisenstein ring.
"""
from collections import Counter
from itertools import combinations, product
import math
import numpy as np

TRITS = (0, 1, 2)
V = np.array(list(product(TRITS, repeat=6)), dtype=np.int64)
S = np.array(list(product(TRITS, repeat=4)), dtype=np.int64)
INDEX = np.array([27, 9, 3, 1])
SCALE = np.array([16, -8, 4, -2, 1])
# Scalar h(delta,clock) = (-1/2) ** (# sites with identity Weyl).
RES_SH = np.column_stack([V[:, :3], -V[:, :3].sum(axis=1)])
RES_CL = np.column_stack([V[:, 3:], np.zeros(729, dtype=np.int64)]) - V[:, 3:].sum(axis=1)[:, None]
SPEC = np.array([[SCALE[(((RES_SH + k) % 3 == 0) & ((RES_CL + l) % 3 == 0)).sum(axis=1)]
                  for k in TRITS] for l in TRITS])
CLOCK_PHASE = S @ S.T % 3
ROOT = ((1, 0), (0, 1), (-1, -1))
ZERO = (0, 0)


def bracket(a, b):
    return (a[:, :3] @ b[:, 3:].T - a[:, 3:] @ b[:, :3].T) % 3


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def conj(x):
    return (x[0] - x[1], -x[1])


def scale(n, x):
    return (n * x[0], n * x[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def semidefinite(matrix):
    """Return rank for a PSD Hermitian input, or reject on a negative pivot."""
    previous = 1
    rank = 0
    while matrix:
        n = len(matrix)
        for j in range(n):
            assert matrix[j][j][1] == 0 and matrix[j][j][0] >= 0, ('diagonal', matrix[j][j])
            if matrix[j][j] == ZERO:
                assert all(x == ZERO for x in matrix[j]), ('zero pivot', j, matrix[j])
        k = next((j for j in range(n) if matrix[j][j] != ZERO), None)
        if k is None:
            return rank
        p = matrix[k][k][0]
        other = [i for i in range(n) if i != k]
        new = []
        for i in other:
            row = []
            for j in other:
                num = sub(scale(p, matrix[i][j]), mul(matrix[i][k], matrix[k][j]))
                assert num[0] % previous == num[1] % previous == 0
                row.append((num[0] // previous, num[1] // previous))
            new.append(row)
        matrix = new
        rank += 1
        previous = p
    return rank


def lagrangians():
    for pivots in combinations(range(6), 3):
        free = [(i, col) for i in range(3)
                for col in range(pivots[i] + 1, 6) if col not in pivots]
        g = np.zeros((3, 6), dtype=np.int64)
        g[np.arange(3), pivots] = 1
        for values in product(TRITS, repeat=len(free)):
            for (i, col), x in zip(free, values):
                g[i, col] = x
            if not bracket(g, g).any():
                yield g.copy()


def zero_profiles(g):
    syndromes = bracket(g, V)
    labels = np.array([9, 3, 1]) @ syndromes
    grouped = np.argsort(labels).reshape(27, 27)
    assert np.all(labels[grouped] == np.arange(27)[:, None])
    for l in (0, 1):
        # The disk minimum is zero exactly at positive sum s with s²=sum H_i².
        # H_i is 16 times the total of the 27 weights in the syndrome.
        H = SPEC[l][:, grouped].sum(axis=2).T
        sums = H.sum(axis=1)
        squares = (H * H).sum(axis=1)
        assert np.all(sums > 0) and np.all(sums * sums >= squares)
        for syn in np.flatnonzero(sums * sums == squares):
            weights = sums[syn] - H[syn]
            weights //= math.gcd(*map(int, weights))
            mass = tuple(int(i) for i in weights)
            assert sorted(mass) in ([1, 1, 4], [0, 1, 1])
            yield (l, syn, mass), grouped[syn, 0]


def shift_generators(g):
    delta = (-bracket(g, V)) % 3
    # Choose commuting residual X-generators dual to the given Z-generators.
    chosen = []
    for j in range(3):
        right = np.eye(3, dtype=int)[:, j:j + 1]
        ids = np.flatnonzero(np.all(delta == right, axis=0))
        if chosen:
            ids = ids[np.all(bracket(np.array(chosen), V[ids]) == 0, axis=0)]
        assert len(ids)
        chosen.append(V[ids[0]])
    result = np.array(chosen)
    assert not bracket(result, result).any()
    return result


def fourier_kernel(g):
    delta = (-bracket(g, V)) % 3
    clock = bracket(shift_generators(g), V)
    labels = np.array([9, 3, 1]) @ delta
    clocks = np.array([9, 3, 1]) @ clock
    H = np.empty((81, 81), dtype=np.int64)
    assert len(set((labels * 27 + clocks).tolist())) == 729
    for l in TRITS:
        for k in TRITS:
            H[(-l % 3) * 27 + labels, k * 27 + clocks] = SPEC[l, k]
    # Return the two integral coefficients of 1296 times each circulant entry.
    coeffs = [H @ (CLOCK_PHASE == e) for e in TRITS]
    return (np.stack([coeffs[0] - coeffs[2], coeffs[1] - coeffs[2]], axis=-1), delta)


SUM = ((S[:, None, :] + S[None, :, :]) % 3) @ INDEX
DIFF = ((S[:, None, :] - S[None, :, :]) % 3) @ INDEX
NEG = DIFF[0]


def chart_data(key, idx, data):
    l, _, mass = key
    array, residual_shift = data
    d = int(((-l % 3) * 27) + np.array([9, 3, 1]) @ residual_shift[:, idx])
    coeff = [-2 if x == 4 else 1 for x in mass] if 4 in mass else list(mass)
    if 4 not in mass:
        coeff[coeff.index(1)] = -1
    pivots = {}
    for t in TRITS:
        a = ZERO
        for k in TRITS:
            a = add(a, scale(coeff[k], ROOT[k * (t - l) % 3]))
        if a != ZERO:
            pivots[t * 27] = a
    assert len(pivots) == 2
    norms = [mul(c, conj(c)) for c in pivots.values()]
    assert norms[0] == norms[1] and norms[0][1] == 0
    den = norms[0][0]

    def H(z, i, j):
        a, b = array[z, DIFF[i, j]]
        return (int(a), int(b))

    Z = {}
    for i in range(81):
        y = ZERO
        for j, c in pivots.items():
            y = add(y, mul(H(d, i, j), c))
        Z[i] = y
    assert all(Z[i] == ZERO for i in pivots), ('stationarity', key)
    return d, pivots, Z, den, H


def chart_blocks(d, pivots, Z, den, H):
    for v in range(81):
        neg = int(NEG[v])
        if v > neg:
            continue
        # z_s is the matrix coordinate E_(s+d+v,s) and w_s is the
        # conjugate of E_(s+d-v,s). Both lists use the graph-chart tangent.
        plus = [i for i in range(81) if i in pivots or SUM[i, v] in pivots]
        minus = [i for i in range(81) if i in pivots or SUM[i, neg] in pivots] if v else []
        n = len(plus) + len(minus)
        assert n <= 8
        M = [[ZERO for _ in range(n)] for _ in range(n)]
        for I, i in enumerate(plus):
            for J, j in enumerate(plus):
                M[I][J] = scale(den, H(SUM[d, v], i, j))
        for I, i in enumerate(minus, start=len(plus)):
            for J, j in enumerate(minus, start=len(plus)):
                M[I][J] = scale(den, conj(H(SUM[d, neg], i, j)))
        if v:
            for j, cj in pivots.items():
                for displacement in (v, neg):
                    i = int(SUM[j, displacement])
                    if i in pivots:
                        continue
                    # The rank-two chart supplies E_(i+d,j) E_(j+d,i) / c_j.
                    # Multiplying by den clears the conjugate denominator.
                    ii = plus.index(j if displacement == v else i)
                    jj = len(plus) + minus.index(i if displacement == v else j)
                    M[ii][jj] = add(M[ii][jj], mul(Z[i], cj))
                    M[jj][ii] = conj(M[ii][jj])
        assert all(M[i][j] == conj(M[j][i]) for i in range(n) for j in range(n))
        yield v, plus, minus, M


def check_profile(key, idx, data):
    chart = chart_data(key, idx, data)
    rank = dim = blocks = 0
    for v, plus, minus, matrix in chart_blocks(*chart):
        try:
            rank += semidefinite(matrix)
        except AssertionError as exc:
            raise RuntimeError((key, v, plus, minus, matrix)) from exc
        dim += len(matrix)
        blocks += 1
    assert dim == 320 and blocks == 41
    return rank


def main():
    counts, ranks = Counter(), Counter()
    n_lagr = 0
    for g in lagrangians():
        n_lagr += 1
        profiles = list(zero_profiles(g))
        if profiles:
            data = fourier_kernel(g)
            for key, candidate in profiles:
                rank = check_profile(key, candidate, data)
                counts[key[0], tuple(sorted(key[2]))] += 1
                ranks[key[0], rank] += 1
    print('Lagrangians:', n_lagr)
    print('Zero profiles by offset and weight type:', sorted(counts.items()))
    print('Complex block ranks by offset:', sorted(ranks.items()))
    assert n_lagr == 1120
    assert counts == {(0, (0, 1, 1)): 1, (0, (1, 1, 4)): 144, (1, (1, 1, 4)): 144}
    assert ranks == {(0, 283): 1, (0, 265): 144, (1, 265): 144}


if __name__ == '__main__':
    main()
