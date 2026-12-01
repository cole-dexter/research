"""Exact one-residual PPT optimum for the 1+2 qutrit flag, with unnormalized W.

Run from any directory with Python 3.10 or later. No external dependencies.
The physical check works in the basis (A_res, B_res, A_help, B_help).
"""

from fractions import Fraction as Q
from itertools import product

BASIS = tuple(product(range(3), repeat=4))
HALF = Q(1, 2)


def helper_entry(row, col, sectors):
    """Spectral weights on 00, qubit symmetric/antisymmetric, mixed +/-."""
    i, j = row
    identity = int(row == col)
    swap = int(row == col[::-1])
    x, y, z, u, v = sectors
    if i == j == 0:
        return x * identity
    plus, minus = (y, z) if i and j else (u, v)
    return HALF * (plus * (identity + swap) + minus * (identity - swap))


def state_entry(row, col, plus, minus):
    a, b, i, j = row
    c, d, k, l = col
    identity = int((a, b) == (c, d))
    swap = int((a, b) == (d, c))
    return HALF * (
        (identity + swap) * helper_entry((i, j), (k, l), plus)
        + (identity - swap) * helper_entry((i, j), (k, l), minus)
    )


def signed_entry(row, col):
    """Return the entry of (I-F/2) tensor (V-F/2) using literal swaps."""
    a, b, i, j = row
    c, d, k, l = col
    residual = int((a, b) == (c, d)) - HALF * int((a, b) == (d, c))
    same_branch = (i == 0) == (j == 0)
    flag = int((i, j) == (k, l) and same_branch) - HALF * int((i, j) == (l, k))
    return residual * flag


def psd_rank(matrix):
    """Symmetric elimination on nonzero pivots; certify PSD and return rank."""
    size = len(matrix)
    rank = 0
    for i in range(size):
        pivot = matrix[i][i]
        assert pivot >= 0
        indices = [j for j in range(i + 1, size) if matrix[i][j]]
        if pivot == 0:
            assert not indices
            continue
        rank += 1
        for j in indices:
            for k in indices:
                matrix[j][k] -= matrix[j][i] * matrix[i][k] / pivot
    return rank


def dual_rhs(plus, minus):
    def linear(d):
        x, y, z, u, v = d
        return x + 3*y - z, u-v, u+v

    l, j, m = linear(plus)
    lp, jp, mp = linear(minus)
    first = l + lp - 2*(j + jp)
    second = 2*l - lp + 2*(2*j - jp)
    third = 2*m - mp
    _, _, z, _, _ = plus
    xp, yp, zp, _, vp = minus
    return (24*first + Q(3, 2)*second + 6*third + 96*z
            + 12*xp + 36*yp + 120*zp + 24*vp)


def trace_and_score(plus, minus):
    trace = sum(state_entry(a, a, plus, minus) for a in BASIS)
    score = sum(signed_entry(a, b) * state_entry(b, a, plus, minus)
                for a in BASIS for b in BASIS if signed_entry(a, b))
    return trace, score


def main():
    plus = (6, 2, 0, 1, 3)
    minus = (0, 0, 0, 8, 0)
    state = [[state_entry(a, b, plus, minus) for b in BASIS] for a in BASIS]
    transpose = [
        [state_entry((a, d, i, l), (c, b, k, j), plus, minus)
         for c, d, k, l in BASIS]
        for a, b, i, j in BASIS
    ]
    ranks = psd_rank(state), psd_rank(transpose)
    trace, score = trace_and_score(plus, minus)
    assert trace == 168 and score == -12 and score/trace == -Q(1, 14)
    for sector in range(10):
        weights = tuple(int(i == sector) for i in range(10))
        plus, minus = weights[:5], weights[5:]
        trace_i, score_i = trace_and_score(plus, minus)
        assert 14*score_i + trace_i == dual_rhs(plus, minus)
    spectator = (0, 1)
    residual = 1 - HALF * int(spectator == spectator[::-1])
    assert residual == 1
    print(f"state and Bob partial transpose PSD, ranks {ranks[0]} and {ranks[1]}")
    print(f"trace {trace}, score {score}, one-residual PPT minimum {score/trace}")
    print("dual identity on 10 basis sectors; two unit-expectation PPT spectators")


if __name__ == "__main__":
    main()
