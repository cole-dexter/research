#!/usr/bin/env python3
"""Exact sample checks for Schmidt number and 2-block positivity of Weyl-diagonal qutrit pairs.

Run with Python 3.10 or newer. Only the standard library is used. These finite
tests supplement the analytic proof; they do not prove a universal inequality.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

POINTS = list(product(range(3), repeat=2))
DIRECTIONS = [(1, 0), (0, 1), (1, 1), (1, 2)]


def shift(m, u, sign=1):
    a, b = POINTS[m]
    return POINTS.index(((a + sign * u[0]) % 3, (b + sign * u[1]) % 3))


PAIRS = [[(shift(m, u), shift(m, u, -1)) for u in DIRECTIONS]
         for m in range(9)]
LINES = sorted({tuple(sorted((m, j, k))) for m in range(9) for j, k in PAIRS[m]})


def line_ok(h):
    a, b, c = h
    return a + b + c >= 0 and a*b + a*c + b*c >= 0


def witness_ok(h):
    return all(line_ok([h[i] for i in line]) for line in LINES)


def test_affine_plane_and_compressions():
    assert len(LINES) == 12
    for pair in combinations(range(9), 2):
        assert sum(set(pair).issubset(line) for line in LINES) == 1
    for h in product(range(-4, 5), repeat=3):
        a, b, c = h
        # Restriction to coordinates (x+y,-x,-y).
        gram_psd = a+b >= 0 and a+c >= 0 and (a+b)*(a+c) >= a*a
        assert gram_psd == line_ok(h)
    # Every pattern on the signed ternary grid, including the all-zero table.
    for h in product((-1, 0, 1), repeat=9):
        assert witness_ok(h) == (min(h) >= 0)
    # A zero eigenvalue on the boundary is allowed.
    for m in range(9):
        h = [F(2)] * 9
        h[m] = -1
        assert witness_ok(h)
        j, k = PAIRS[m][0]
        h[j], h[k] = F(3, 2), 3
        assert witness_ok(h)
        h[j] -= F(1, 10**9)
        assert not witness_ok(h)
        h[j] = 0
        assert not witness_ok(h)


# Eisenstein integers are represented by a+b*w, w^2=-1-w.
def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c-b*d)


def conjugate(x):
    a, b = x
    return (a-b, -b)


def norm(x):
    a, b = x
    return a*a-a*b+b*b


def esum(items):
    value = (0, 0)
    for item in items:
        value = add(value, item)
    return value


W = [(1, 0), (0, 1), (-1, -1)]


def coefficients(matrix):
    # tr(D_j^* C) in D_(a,b)=X^a Z^b; no normalization needed for signs.
    return [esum(mul(W[-b*r % 3], matrix[(r+a) % 3][r]) for r in range(3))
            for a, b in POINTS]


def check_line_example():
    # Diagonal singular C=(1-w)I-Z+w Z^2.  The r=0 diagonal is zero.
    coeff = [(1, -1), (-1, 0), (0, 1)]
    diag = [esum(mul(c, W[b*r % 3]) for b, c in enumerate(coeff)) for r in range(3)]
    assert diag[0] == (0, 0) and all(norm(c) > 0 for c in diag[1:])
    C = [[diag[r] if r == s else (0, 0) for s in range(3)] for r in range(3)]
    recovered = coefficients(C)
    assert [norm(z) for z in recovered] == [27, 9, 9] + [0]*6
    # Bell twirl kills each distinct coefficient pair by Weyl character orthogonality.
    for (a, b), (c, d) in combinations(POINTS, 2):
        assert esum(W[(p*(b-d)-q*(a-c)) % 3] for p, q in POINTS) == (0, 0)
    # Equal spectrum on 0,(1,0),(0,1) is separated from Schmidt number <=2.
    i, j = POINTS.index((1, 0)), POINTS.index((0, 1))
    h = [F(2)]*9
    h[0] = -1
    for v, w in PAIRS[0]:
        if v in (i, j):
            h[v], h[w] = F(6, 5), 6
    assert witness_ok(h)
    assert (3*h[0] + h[i] + h[j])/5 == F(-3, 25)


def pair_decomposition(weights):
    # Circle [0,2S), each label occupies a contiguous arc of length 2*w.
    # Opposite points have different labels because every arc has length <=S.
    total = sum(weights)
    labels = [i for i, w in enumerate(weights) for _ in range(2*w)]
    base = [0]*9
    for i, j in zip(labels[:total], labels[total:]):
        assert i != j
        base[i] += 1
        base[j] += 1
    assert base == [2*w for w in weights]


def state_check(amplitudes):
    # Rational probabilities proportional to squares make every radical exact.
    weights = [a*a for a in amplitudes]
    total = sum(weights)
    if total == 0:
        return
    m = weights.index(max(weights))
    pairs = PAIRS[m]
    capacity = sum((amplitudes[j]+amplitudes[k])**2 for j, k in pairs)
    if 2*weights[m] <= total:
        assert weights[m] <= capacity
        pair_decomposition(weights)
        return
    if weights[m] <= capacity:
        # Allocate the maximum mass among its four lines. Each triple must
        # admit a singular superposition, i.e. its square roots form a triangle.
        lower = [(amplitudes[j]-amplitudes[k])**2 for j, k in pairs]
        upper = [(amplitudes[j]+amplitudes[k])**2 for j, k in pairs]
        remainder = weights[m]-sum(lower)
        assert remainder >= 0
        for d in range(4):
            used = min(remainder, upper[d]-lower[d])
            lower[d] += used
            remainder -= used
        assert remainder == 0 and sum(lower) == weights[m]
        for x, (j, k) in zip(lower, pairs):
            assert (x-weights[j]-weights[k])**2 <= 4*weights[j]*weights[k]
    else:
        # Strict separation, including singleton support in a line.  The
        # positive epsilon realizes the limiting infimum with finite weights.
        h = [None]*9
        h[m] = -1
        epsilon = F(weights[m]-capacity, 2*(total+1))
        for j, k in pairs:
            a, b = amplitudes[j], amplitudes[k]
            if a and b:
                ratio = F(b, a)
            elif a:
                ratio = epsilon
            elif b:
                ratio = 1/epsilon
            else:
                ratio = F(1)
            h[j], h[k] = 1+ratio, 1+1/ratio
        assert witness_ok(h)
        assert sum(x*y for x, y in zip(weights, h)) < 0


def check_general_singular_samples():
    rng = Random(20261201)
    for case in range(250):
        def sample():
            return (rng.randrange(-2, 3), rng.randrange(-2, 3))
        A = [[sample() for _ in range(2)] for _ in range(3)]
        B = [[sample() for _ in range(3)] for _ in range(2)]
        C = [[esum(mul(A[i][r], B[r][j]) for r in range(2)) for j in range(3)]
             for i in range(3)]
        w = [norm(z) for z in coefficients(C)]
        assert sum(w) == 3*sum(norm(z) for row in C for z in row)
        for m in range(9):
            h = [None]*9
            h[m] = -1
            for i, j in PAIRS[m]:
                ratio = F(rng.randrange(1, 10), rng.randrange(1, 10))
                h[i], h[j] = 1+ratio, 1+1/ratio
            assert witness_ok(h) and sum(a*b for a, b in zip(h, w)) >= 0
        # Independently check purity Parseval for arbitrary unnormalized vectors.
        x = [sample() for _ in range(3)]
        P = [[mul(x[i], conjugate(x[j])) for j in range(3)] for i in range(3)]
        v = [norm(z) for z in coefficients(P)]
        assert all(v[j] == v[k] for j, k in PAIRS[0])
        assert sum(v[j] for j, _ in PAIRS[0]) == sum(norm(z) for z in x)**2


if __name__ == '__main__':
    test_affine_plane_and_compressions()
    check_line_example()
    for amplitudes in product(range(3), repeat=9):
        state_check(amplitudes)
    check_general_singular_samples()
    print("12 lines and all 36 point pairs verified.")
    print("729 compressed three-weight tests and 19,683 signed Bell tables passed.")
    print("19,682 nonzero squared-amplitude tables decomposed or strictly separated.")
    print("2,250 exact rank-at-most-two expectation checks and 250 Weyl purity identities passed.")
    print("Isospectral example: collinear singular decomposition and noncollinear witness -3/25.")
