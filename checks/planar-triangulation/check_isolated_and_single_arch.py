#!/usr/bin/env python3
"""Standalone exact verifier for isolated-defects-and-single-arch.md.

Uses only the Python standard library (`collections`, `fractions`, `itertools`, `random`)
and runs under `python3 -I`. Verifies:
1. Theorem 1: All-path envelope nonnegativity min_{p in GridPath(r,s)} sum G_{i,j} >= 0
   whenever one profile has isolated defects (da[i] * da[i+1] == 0) across exhaustive
   ternary pairs (unequal and coprime row counts), signed/fractional/tied profiles up to
   r, s <= 10, open arch-strip subpaths, and step-by-step N_R potential telescoping,
   plus a crossed 2D consecutive-row geometric replay at coprime (r, s) = (6, 5).
2. Proposition 1: Exact coprime (r, s) = (14, 13) counterexample where 6 negative
   isolated-defect columns charge the same vertical step (14, 11) -> (14, 12) with
   surp(14) = 5 < 6 = demand(14), while the path gain is +134 > 0 and the minimum
   gain over all 20,058,300 monotone paths is +42 > 0.
3. Theorems 2 & 3: Equal-length single-arch profiles with adjacent defects — exact
   replay of a = b = (0, 1, 2, 0) on path ENEENN (gain -1, Bresenham weight 0,
   weighted total Phi_{3,3} = 0); verification of the nonlinear monotone-difference
   single-arch lower bound Phi_{N,N}(a, b) >= #{m : (b - a)_{m+1} != (b - a)_m};
   verification of the unconditional pure-positivity staircase theorem through N <= 4;
   and the N = 6 counterexample refuting R(a, b) >= R(a + b, a + b).
"""

from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import random


def _int_hull_contacts_and_defects(seq):
    """Exact integer lower-hull contact list (including collinear contacts) and defects."""
    n = len(seq) - 1
    verts = []
    for i, y in enumerate(seq):
        while len(verts) >= 2 and (
            (verts[-1][0] - verts[-2][0]) * (y - verts[-2][1])
            - (verts[-1][1] - verts[-2][1]) * (i - verts[-2][0])
            <= 0
        ):
            verts.pop()
        verts.append((i, y))
    contacts = []
    defects = [0] * (n + 1)
    idx = 0
    for i in range(n + 1):
        while idx + 1 < len(verts) and verts[idx + 1][0] < i:
            idx += 1
        if verts[idx][0] == i:
            contacts.append(i)
        else:
            x0, y0 = verts[idx]
            x1, y1 = verts[idx + 1]
            lhs = (x1 - x0) * seq[i]
            rhs = (x1 - x0) * y0 + (i - x0) * (y1 - y0)
            if lhs == rhs:
                contacts.append(i)
            elif lhs > rhs:
                defects[i] = 1
    return contacts, defects


def _frac_hull_contacts_and_env(seq):
    """Exact Fraction lower-hull envelope, contact list, and defect indicators."""
    n = len(seq) - 1
    pts = [(i, Fraction(seq[i])) for i in range(n + 1)]
    verts = []
    for cur in pts:
        while len(verts) >= 2 and (
            (verts[-1][0] - verts[-2][0]) * (cur[1] - verts[-2][1])
            - (verts[-1][1] - verts[-2][1]) * (cur[0] - verts[-2][0])
            <= 0
        ):
            verts.pop()
        verts.append(cur)
    env = []
    idx = 0
    for i in range(n + 1):
        while idx + 1 < len(verts) and verts[idx + 1][0] < i:
            idx += 1
        if verts[idx][0] == i:
            env.append(verts[idx][1])
        else:
            x0, y0 = verts[idx]
            x1, y1 = verts[idx + 1]
            env.append(y0 + Fraction(i - x0, x1 - x0) * (y1 - y0))
    contacts = [i for i in range(n + 1) if pts[i][1] == env[i]]
    defects = [1 if (0 < i < n and pts[i][1] > env[i]) else 0 for i in range(n + 1)]
    return env, contacts, defects


def _gain_matrix_int(r, s, a, b, da=None, db=None):
    """Exact integer matrix G[i][j] (0 < i + j < r + s) and cmin contacts."""
    if da is None:
        _, da = _int_hull_contacts_and_defects(a)
    if db is None:
        _, db = _int_hull_contacts_and_defects(b)
    S = [
        sorted({a[i] + b[k - i] for i in range(max(0, k - s), min(r, k) + 1)})
        for k in range(r + s + 1)
    ]
    cmin = [S[k][0] for k in range(r + s + 1)]
    _, dc = _int_hull_contacts_and_defects(cmin)
    G = [[0] * (s + 1) for _ in range(r + 1)]
    for i in range(r + 1):
        for j in range(s + 1):
            k = i + j
            if 0 < k < r + s:
                G[i][j] = 2 * S[k].index(a[i] + b[j]) + dc[k] - da[i] - db[j]
    return G, S


def _min_path_gain_from_G(r, s, G):
    dp = [[10**9] * (s + 1) for _ in range(r + 1)]
    dp[0][0] = 0
    for i in range(r + 1):
        for j in range(s + 1):
            if i == 0 and j == 0:
                continue
            g = G[i][j] if (i + j < r + s) else 0
            if i > 0 and dp[i - 1][j] + g < dp[i][j]:
                dp[i][j] = dp[i - 1][j] + g
            if j > 0 and dp[i][j - 1] + g < dp[i][j]:
                dp[i][j] = dp[i][j - 1] + g
    return dp[r][s]


def bresenham_weights(r, s):
    """Exact Bresenham visit counts W[i, j] (0 < i + j < r + s)."""
    def nd(d):
        if d < -(s - 1) or d > r - 1:
            return 0
        return min(r, s, r - d, s + d)

    counts = Counter()
    for k in range(1, r + s):
        ik = (k * r) // (r + s)
        if (k * r) % (r + s) == 0:
            counts[ik, k - ik] = 2 * r * s
        else:
            theta = (r + s) * ik - (k - 1) * r
            w_minus = sum(2 * nd(d) for d in range(-(s - 1), theta)) + nd(theta)
            w_plus = nd(theta) + sum(2 * nd(d) for d in range(theta + 1, r))
            if w_minus:
                counts[ik, k - ik] = w_minus
            if w_plus:
                counts[ik + 1, k - ik - 1] = w_plus
    return counts


def eval_phi_exact(r, s, a, b):
    """Exact Fraction value of Phi_{r,s}(a, b)."""
    _, ja, da = _frac_hull_contacts_and_env(a)
    _, jb, db = _frac_hull_contacts_and_env(b)
    S = [
        sorted({Fraction(a[i]) + Fraction(b[k - i]) for i in range(max(0, k - s), min(r, k) + 1)})
        for k in range(r + s + 1)
    ]
    _, _, dc = _frac_hull_contacts_and_env([S[k][0] for k in range(r + s + 1)])
    W = bresenham_weights(r, s)
    less_term = sum(
        Fraction(wij, r * s) * S[i + j].index(Fraction(a[i]) + Fraction(b[j]))
        for (i, j), wij in W.items()
    )
    return (
        Fraction(sum(dc))
        + less_term
        - (1 + Fraction(s, r)) * sum(da)
        - (1 + Fraction(r, s)) * sum(db)
    )


def verify_theorem_1_and_proposition_1():
    # 1a. Exhaustive ternary check across unequal & coprime (r, s) with isolated defects (including D_A >= 2)
    exhaustive_pairs = 0
    multi_defect_pairs = 0
    for r, s in ((4, 3), (4, 4), (4, 5), (5, 3)):
        a_iso = []
        for a in itertools.product((0, 1, 2), repeat=r + 1):
            _, da = _int_hull_contacts_and_defects(a)
            if all(not (da[i] and da[i + 1]) for i in range(r)):
                a_iso.append((a, da, sum(da)))
        b_all = [(b, _int_hull_contacts_and_defects(b)[1]) for b in itertools.product((0, 1, 2), repeat=s + 1)]
        for a, da, cnt_da in a_iso:
            for b, db in b_all:
                G, _ = _gain_matrix_int(r, s, a, b, da, db)
                assert _min_path_gain_from_G(r, s, G) >= 0
                exhaustive_pairs += 1
                if cnt_da >= 2:
                    multi_defect_pairs += 1
    assert exhaustive_pairs == 165078
    assert multi_defect_pairs == 45198

    # 1b. Random signed, fractional, and tied isolated-defect profiles (open strips + N_R potential steps)
    rng = random.Random(20261202)
    for trial in range(700):
        r = rng.randint(4, 10)
        s = rng.randint(3, 10)
        denom = 2 if trial % 4 == 0 else 1
        slope = Fraction(rng.randint(-5, 3), denom)
        a = [Fraction(0)]
        for _ in range(r):
            a.append(a[-1] + slope)
            slope += Fraction(rng.randint(0, 3), denom)
        i = 1
        while i < r:
            if rng.random() < 0.75:
                a[i] = (a[i - 1] + a[i + 1]) / 2 + Fraction(rng.randint(1, 7), denom)
                i += 2
            else:
                i += 1
        b = [Fraction(rng.randint(-10, 10), denom) for _ in range(s + 1)]

        ua, ja, da = _frac_hull_contacts_and_env(a)
        ub, jb, db = _frac_hull_contacts_and_env(b)
        assert all(not (da[x] and da[x + 1]) for x in range(r))
        S = [
            sorted({a[x] + b[k - x] for x in range(max(0, k - s), min(r, k) + 1)})
            for k in range(r + s + 1)
        ]
        _, _, dc = _frac_hull_contacts_and_env([S[k][0] for k in range(r + s + 1)])
        G = [[0] * (s + 1) for _ in range(r + 1)]
        for x in range(r + 1):
            for y in range(s + 1):
                if 0 < x + y < r + s:
                    G[x][y] = 2 * S[x + y].index(a[x] + b[y]) + dc[x + y] - da[x] - db[y]
        assert _min_path_gain_from_G(r, s, G) >= 0

        # Check open arch-strip nonnegativity on every arch [v0, v1] of b
        for q in range(len(jb) - 1):
            v0, v1 = jb[q], jb[q + 1]
            if v1 - v0 <= 1:
                continue
            dp = [[10**9] * (v1 - v0) for _ in range(r + 1)]
            for x in range(r + 1):
                dp[x][1] = G[x][v0 + 1]
            for x in range(r + 1):
                for dy in range(1, v1 - v0):
                    g = G[x][v0 + dy]
                    if x > 0:
                        dp[x][dy] = min(dp[x][dy], dp[x - 1][dy] + g)
                    if dy > 1:
                        dp[x][dy] = min(dp[x][dy], dp[x][dy - 1] + g)
            assert min(dp[x][v1 - v0 - 1] for x in range(r + 1)) >= 0

    # 1c. Verify N_R column-step potential inequality on single-arch b and nondecreasing ua
    for _ in range(400):
        r, s = rng.randint(4, 9), rng.randint(4, 9)
        sl = rng.randint(0, 3)  # includes flat 0-slope plateaus!
        a = [0]
        for _ in range(r):
            a.append(a[-1] + sl)
            sl += rng.randint(0, 2)
        for x in range(1, r, 2):
            if rng.random() < 0.8:
                a[x] = (a[x - 1] + a[x + 1]) // 2 + rng.randint(1, 6)
        b = [0] + [rng.randint(1, 12) for _ in range(s - 1)] + [0]
        _, da = _int_hull_contacts_and_defects(a)
        assert all(not (da[x] and da[x + 1]) for x in range(r))
        G, _ = _gain_matrix_int(r, s, a, b)

        def nr(col, row):
            return sum(1 for c in range(1, col + 1) if da[c] == 1 and (c - 1) + s > col + row)

        for col in range(1, r + 1):
            for j1 in range(1, s):
                csum = 0
                for j2 in range(j1, s):
                    csum += G[col][j2]
                    assert csum + nr(col, j2) - nr(col - 1, j1) >= 0

    # 1d. Proposition 1: Exact coprime (14, 13) counterexample to single-vertical-step charging
    r14, s13 = 14, 13
    a14 = [i * i + (2 if (i % 2 == 1 and i < r14) else 0) for i in range(r14 + 1)]
    b13 = [0, 1] + [1000] * (s13 - 2) + [0]
    _, da14 = _int_hull_contacts_and_defects(a14)
    assert sum(da14) == 7 and all(not (da14[i] and da14[i + 1]) for i in range(r14))
    G14, _ = _gain_matrix_int(r14, s13, a14, b13, da14)
    path14 = (
        [(0, 0), (0, 1)]
        + [(i, 1) for i in range(1, r14 - 1)]
        + [(r14 - 2, j) for j in range(2, s13 - 1)]
        + [(r14 - 1, s13 - 2), (r14, s13 - 2), (r14, s13 - 1), (r14, s13)]
    )
    assert len(path14) == r14 + s13 + 1
    col_sums = defaultdict(int)
    for i, j in path14[1:-1]:
        col_sums[i] += G14[i][j]
    neg_cols = sorted(c for c, v in col_sums.items() if v < 0)
    assert neg_cols == [1, 3, 5, 7, 9, 11]
    # Every negative column c has Type R (tau_2 = 0 <= 2c = sigma_c) with v_+ = 13,
    # and the unique vertical step (i*, 11) -> (i*, 12) along path14 lies in column i* = 14:
    step_11_12 = [
        path14[k][0]
        for k in range(len(path14) - 1)
        if path14[k][1] == 11 and path14[k + 1][1] == 12
    ]
    assert step_11_12 == [14]
    assert col_sums[14] == 5 < 6 == len(neg_cols)  # single-step charging fails!
    assert col_sums[12] == 132 and col_sums[13] == 3
    assert sum(col_sums.values()) == 134 > 0
    assert _min_path_gain_from_G(r14, s13, G14) == 42 > 0

    # 1e. Explicit 2D consecutive-row geometric sumset replay at coprime (r, s) = (6, 5)
    # Left side: A misses 3 isolated left endpoints at rows 1, 3, 5; B misses all 4 interior left endpoints!
    # Right side: B misses 2 isolated right endpoints at rows 1, 3; A misses all 5 interior right endpoints!
    left_a = [0, 1, 0, 1, 0, 1, 0]
    right_a = [6, 5, 5, 5, 5, 5, 6]
    left_b = [0, 1, 1, 1, 1, 0]
    right_b = [6, 5, 6, 5, 6, 6]
    A = {(x, y) for y, (lo, hi) in enumerate(zip(left_a, right_a)) for x in range(lo, hi + 1)}
    B = {(x, y) for y, (lo, hi) in enumerate(zip(left_b, right_b)) for x in range(lo, hi + 1)}
    C = {(ax + bx, ay + by) for (ax, ay) in A for (bx, by) in B}

    def rect_tau(pts):
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
        assert {(x0, y0), (x0, y1), (x1, y0), (x1, y1)} <= pts
        bnd = sum(1 for (x, y) in pts if x in (x0, x1) or y in (y0, y1))
        return 2 * len(pts) - bnd - 2

    ta, tb, tc = rect_tau(A), rect_tau(B), rect_tau(C)
    assert Fraction(tc) >= (1 + Fraction(5, 6)) * ta + (1 + Fraction(6, 5)) * tb


def verify_theorems_2_and_3():
    # 2a. Exact replay of a = b = (0, 1, 2, 0) (N = 3) and path ENEENN
    a3 = [0, 1, 2, 0]
    b3 = [0, 1, 2, 0]
    G3, _ = _gain_matrix_int(3, 3, a3, b3)
    W3 = bresenham_weights(3, 3)
    # Path ENEENN: (0,0) ->E (1,0) ->N (1,1) ->E (2,1) ->E (3,1) ->N (3,2) ->N (3,3)
    eneenn = [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2), (3, 3)]
    gain_eneenn = sum(G3[i][j] for (i, j) in eneenn[1:-1])
    assert gain_eneenn == -1
    assert W3[3, 1] == 0  # (3, 1) is outside Bresenham support, so path ENEENN has weight 0!
    assert eval_phi_exact(3, 3, a3, b3) == 0

    # 2b. Theorem 2: Nonlinear monotone-difference single-arch profiles (arbitrary adjacent defects & ties)
    rng = random.Random(20260212)
    for _ in range(1500):
        N = rng.randint(2, 10)
        # Single-arch a with a_0 = a_N = 0 and a_1..a_{N-1} > 0
        a = [0] + [rng.randint(1, 20) for _ in range(N - 1)] + [0]
        # Build nondecreasing phi with phi_0 = 0 and phi_N >= 0 such that b_j = a_j + phi_j > j/N * phi_N
        phi = [0]
        for _ in range(N):
            phi.append(phi[-1] + rng.choice([0, 0, 1, 2, 5]))
        if rng.random() < 0.5:
            phi = [-x for x in reversed(phi)]
        # Shift b_j = a_j + phi_j; ensure single-arch J_B = {0, N} by lifting interior if needed
        b = [a[j] + phi[j] for j in range(N + 1)]
        # Check single-arch condition N * b_j > N * b_0 + j * (b_N - b_0)
        if all(N * b[j] > N * b[0] + j * (b[N] - b[0]) for j in range(1, N)):
            ja, da = _int_hull_contacts_and_defects(a)
            jb, db = _int_hull_contacts_and_defects(b)
            assert ja == [0, N] and jb == [0, N]
            assert sum(da) == N - 1 and sum(db) == N - 1
            jumps = sum(1 for m in range(N) if (b[m + 1] - a[m + 1]) != (b[m] - a[m]))
            S = [
                sorted({a[i] + b[k - i] for i in range(max(0, k - N), min(N, k) + 1)})
                for k in range(2 * N)
            ]
            r_val = 2 * sum(S[2 * m].index(a[m] + b[m]) for m in range(1, N)) + sum(
                S[2 * m + 1].index(a[m + 1] + b[m]) + S[2 * m + 1].index(a[m] + b[m + 1])
                for m in range(N)
            )
            phi_val = r_val - 2 * (N - 1)
            assert phi_val >= jumps >= 0

    # 2c. Theorem 3: Unconditional pure-positivity staircase theorem for 1 <= N <= 4
    # Exhaustive check at N = 2 (1..7), N = 3 (1..6), and N = 4 (1..4)
    for N, alpha in ((2, range(1, 8)), (3, range(1, 7)), (4, range(1, 5))):
        for a_int in itertools.product(alpha, repeat=N - 1):
            for b_int in itertools.product(alpha, repeat=N - 1):
                for bN in range(0, max(alpha) + 1):
                    a = (0,) + a_int + (0,)
                    b = (0,) + b_int + (bN,)
                    S = [
                        sorted({a[i] + b[k - i] for i in range(max(0, k - N), min(N, k) + 1)})
                        for k in range(2 * N)
                    ]
                    lm = sum(S[2 * m].index(a[m] + b[m]) for m in range(1, N)) + sum(
                        S[2 * m + 1].index(a[m + 1] + b[m]) for m in range(N)
                    )
                    lp = sum(S[2 * m].index(a[m] + b[m]) for m in range(1, N)) + sum(
                        S[2 * m + 1].index(a[m] + b[m + 1]) for m in range(N)
                    )
                    assert lm >= N - 1 and lp >= N - 1

    # 2d. Exact N = 6 counterexample refuting R(a, b) >= R(a + b, a + b) on single-arch profiles
    a6 = [0, 2, 4, 2, 4, 2, 0]
    b6 = [0, 2, 4, 6, 4, 2, 0]
    h6 = [a6[i] + b6[i] for i in range(7)]
    phi_ab = eval_phi_exact(6, 6, a6, b6)
    phi_hh = eval_phi_exact(6, 6, h6, h6)
    assert phi_ab == 8 > 0
    assert phi_hh == 14 > phi_ab  # Phi(a, b) - Phi(h, h) = R(a, b) - R(h, h) = -6 < 0!


if __name__ == "__main__":
    verify_theorem_1_and_proposition_1()
    verify_theorems_2_and_3()
    print("All exact checks for isolated-defects-and-single-arch passed.")
