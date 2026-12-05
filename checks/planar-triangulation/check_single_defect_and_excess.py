#!/usr/bin/env python3
"""Standalone exact verifier for single-defect-and-slope-excess.md.

Uses only the Python standard library (`fractions.Fraction`, `collections`, `itertools`,
`random`) and runs under `python3 -I`. Verifies:
1. Theorem 1: Exact slope-block contact decomposition J_C cap I_m^C = U_m + V_m,
   universal defect-slope identity sum_{k=1}^{r+s-1} dC_k = D_A + D_B - E,
   closed-form two-point Bresenham anti-diagonal support from trapezoidal offset
   counts N(d) = min(r, s, r - d, s + d), and the global monotone-path contact
   witness bound (>= E interior contact levels missed along every monotone path),
   including heavy-tie and shared-slope sequences.
2. Theorem 2: All-path nonnegativity min_{p in GridPath(r,s)} sum G_{i,j} >= 0
   across exhaustive ternary sequences and signed random/tied sequences whenever
   D_A <= 1 for arbitrary (r, s), plus an explicit 2D consecutive-row geometric
   instance (r = 4, s = 5, gcd(4, 5) = 1) with common-side missing endpoints.
3. Theorem 3: Exact commensurable periodic-ramp equality Phi_{pd, qd}(a, b) = 0
   across (p, q, d), local-to-global arch-rectangle gain monotonicity, exact
   rational LP dual certificate on (r, s) = (4, 6), and the (10, 10) symmetric
   dyadic tent counterexample refuting the NW/SE directional-minima cap.
"""

from collections import Counter
from fractions import Fraction
import itertools
import random


def lower_hull_with_contacts(seq):
    """Return (envelope_values, contact_indices, faces) in exact Fraction arithmetic.

    Each face is (slope, contact_list) for maximal non-degenerate lower edges; if the
    entire sequence is a single point (not used here), faces is empty.
    """
    n = len(seq) - 1
    pts = [(i, Fraction(seq[i])) for i in range(n + 1)]
    # Strictly convex vertices first (pop collinear intermediate points with <= 0)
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
    faces = []
    for m in range(len(verts) - 1):
        x0, y0 = verts[m]
        x1, y1 = verts[m + 1]
        slope = Fraction(y1 - y0, x1 - x0)
        face_contacts = [i for i in contacts if x0 <= i <= x1]
        faces.append((slope, face_contacts))
    return env, contacts, faces


def bresenham_weights_sim(r, s):
    """Exact visit counts W[i, j] (0 < i + j < r + s) by direct simulation."""
    counts = Counter()
    for a_off in range(s):
        for b_off in range(r):
            for tie in (0, 1):
                evs = sorted(
                    [(i * s + a_off, tie, 1, 0) for i in range(r)]
                    + [(j * r + b_off, 1 - tie, 0, 1) for j in range(s)]
                )
                i = j = 0
                for _, _, di, dj in evs:
                    i += di
                    j += dj
                    if i + j < r + s:
                        counts[i, j] += 1
    return counts


def bresenham_weights_closed(r, s):
    """Closed-form two-point anti-diagonal weights from trapezoidal N(d)."""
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
            assert w_plus + w_minus == 2 * r * s
            if w_minus:
                counts[ik, k - ik] = w_minus
            if w_plus:
                counts[ik + 1, k - ik - 1] = w_plus
    return counts


def compute_shared_slope_excess(faces_a, faces_b, r, s):
    """Compute E = sum_m (|U_m + V_m| - |U_m| - |V_m| + 1) across all slopes."""
    slopes = sorted({sl for sl, _ in faces_a} | {sl for sl, _ in faces_b})
    map_a = {sl: fc for sl, fc in faces_a}
    map_b = {sl: fc for sl, fc in faces_b}

    # Helper to find the unique supporting vertex when a slope is not an edge of a or b
    def exposed_set(faces, n, mmap, sigma):
        if sigma in mmap:
            return mmap[sigma]
        for sl, fc in faces:
            if sigma < sl:
                return [fc[0]]
        return [faces[-1][1][-1]] if faces else [0]

    excess = 0
    blocks = []
    for sigma in slopes:
        um = exposed_set(faces_a, r, map_a, sigma)
        vm = exposed_set(faces_b, s, map_b, sigma)
        sumset = sorted({u + v for u in um for v in vm})
        em = len(sumset) - len(um) - len(vm) + 1
        assert em >= 0
        excess += em
        blocks.append((sigma, um, vm, sumset))
    return excess, blocks


def min_monotone_path_gain(r, s, a, b):
    """Exact minimum of sum_{(i,j) in p_int} G_{i,j} over ALL GridPath(r, s)."""
    ua, ja, fa = lower_hull_with_contacts(a)
    ub, jb, fb = lower_hull_with_contacts(b)
    da = [1 if (0 < i < r and Fraction(a[i]) > ua[i]) else 0 for i in range(r + 1)]
    db = [1 if (0 < j < s and Fraction(b[j]) > ub[j]) else 0 for j in range(s + 1)]
    S = [
        sorted({Fraction(a[i]) + Fraction(b[k - i]) for i in range(max(0, k - s), min(r, k) + 1)})
        for k in range(r + s + 1)
    ]
    cmin = [S[k][0] for k in range(r + s + 1)]
    uc, jc, _ = lower_hull_with_contacts(cmin)
    dc = [1 if (0 < k < r + s and cmin[k] > uc[k]) else 0 for k in range(r + s + 1)]

    G = [[0] * (s + 1) for _ in range(r + 1)]
    for i in range(r + 1):
        for j in range(s + 1):
            k = i + j
            if 0 < k < r + s:
                val = Fraction(a[i]) + Fraction(b[j])
                less = S[k].index(val)
                G[i][j] = 2 * less + dc[k] - da[i] - db[j]

    dp = [[10**9] * (s + 1) for _ in range(r + 1)]
    dp[0][0] = 0
    for i in range(r + 1):
        for j in range(s + 1):
            if i == 0 and j == 0:
                continue
            g = G[i][j] if (i + j < r + s) else 0
            if i > 0:
                dp[i][j] = min(dp[i][j], dp[i - 1][j] + g)
            if j > 0:
                dp[i][j] = min(dp[i][j], dp[i][j - 1] + g)
    return dp[r][s], G, ua, ja, fa, ub, jb, fb, uc, jc, dc, S


def eval_phi(r, s, a, b, W=None):
    """Exact Fraction value of Phi_{r,s}(a, b)."""
    if W is None:
        W = bresenham_weights_closed(r, s)
    _, _, ua, ja, fa, ub, jb, fb, uc, jc, dc, S = min_monotone_path_gain(r, s, a, b)
    da_cnt = (r + 1) - len(ja)
    db_cnt = (s + 1) - len(jb)
    less_term = sum(
        Fraction(W[i, j], r * s) * S[i + j].index(Fraction(a[i]) + Fraction(b[j]))
        for (i, j) in W
    )
    return (
        Fraction(sum(dc))
        + less_term
        - (1 + Fraction(s, r)) * da_cnt
        - (1 + Fraction(r, s)) * db_cnt
    )


def verify_theorem_1():
    # 1a. Closed-form 2-point Bresenham weights match simulation for all 1 <= r, s <= 9
    for r in range(1, 10):
        for s in range(1, 10):
            assert bresenham_weights_sim(r, s) == bresenham_weights_closed(r, s)

    # 1b. Slope-block contact identity, sum dC = D_A + D_B - E, and monotone-path >= E bound
    rng = random.Random(20261202)
    tested_excess_pos = 0
    for trial in range(600):
        r = rng.randint(2, 6)
        s = rng.randint(2, 6)
        if trial % 3 == 0:
            a = [0] + [rng.choice([0, 1, 2]) for _ in range(r - 1)] + [0]
            b = [0] + [rng.choice([0, 1, 2]) for _ in range(s - 1)] + [0]
        else:
            alphabet = [-2, -1, 0, 1, 2] if trial % 3 == 1 else list(range(-8, 9))
            a = [rng.choice(alphabet) for _ in range(r + 1)]
            b = [rng.choice(alphabet) for _ in range(s + 1)]
        _, _, ua, ja, fa, ub, jb, fb, uc, jc, dc, S = min_monotone_path_gain(r, s, a, b)
        E, blocks = compute_shared_slope_excess(fa, fb, r, s)
        if E > 0:
            tested_excess_pos += 1
        for _, um, vm, sumset in blocks:
            i_lo, i_hi = um[0] + vm[0], um[-1] + vm[-1]
            jc_in_block = [k for k in jc if i_lo <= k <= i_hi]
            assert jc_in_block == sumset

        da_cnt = (r + 1) - len(ja)
        db_cnt = (s + 1) - len(jb)
        assert len(jc) == len(ja) + len(jb) - 1 + E
        assert sum(dc) == da_cnt + db_cnt - E

        # Verify pure defect-slope formula for Phi_{r,s}(a, b)
        W = bresenham_weights_closed(r, s)
        phi_1 = eval_phi(r, s, a, b, W)
        less_term = sum(
            Fraction(W[i, j], r * s) * S[i + j].index(Fraction(a[i]) + Fraction(b[j]))
            for (i, j) in W
        )
        phi_2 = less_term - Fraction(s, r) * da_cnt - Fraction(r, s) * db_cnt - E
        assert phi_1 == phi_2

        # Verify Global Monotone-Path Contact Lemma on random monotone paths
        ja_set, jb_set, jc_int = set(ja), set(jb), set(jc) - {0, r + s}
        steps = [1] * r + [0] * s
        for _ in range(5):
            rng.shuffle(steps)
            ci = cj = 0
            missed_contacts = 0
            for k, st in enumerate(steps, 1):
                if st:
                    ci += 1
                else:
                    cj += 1
                if k in jc_int and (ci, cj) not in {(u, v) for u in ja_set for v in jb_set}:
                    assert Fraction(a[ci]) + Fraction(b[cj]) > uc[k]
                    missed_contacts += 1
            assert missed_contacts >= E
    assert tested_excess_pos >= 150


def _int_hull_defects(seq):
    """Exact integer lower-hull defect indicators (1 if seq[i] > lower_hull(i))."""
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
    defects = [0] * (n + 1)
    idx = 0
    for i in range(1, n):
        while idx + 1 < len(verts) and verts[idx + 1][0] < i:
            idx += 1
        if verts[idx][0] != i:
            x0, y0 = verts[idx]
            x1, y1 = verts[idx + 1]
            if (x1 - x0) * seq[i] > (x1 - x0) * y0 + (i - x0) * (y1 - y0):
                defects[i] = 1
    return defects


def _min_path_gain_int(r, s, a, b, da=None, db=None):
    """Exact integer minimum of sum_{(i,j) in p_int} G_{i,j} over GridPath(r, s)."""
    if da is None:
        da = _int_hull_defects(a)
    if db is None:
        db = _int_hull_defects(b)
    S = [
        sorted({a[i] + b[k - i] for i in range(max(0, k - s), min(r, k) + 1)})
        for k in range(r + s + 1)
    ]
    cmin = [S[k][0] for k in range(r + s + 1)]
    dc = _int_hull_defects(cmin)
    dp = [[10**9] * (s + 1) for _ in range(r + 1)]
    dp[0][0] = 0
    for i in range(r + 1):
        for j in range(s + 1):
            if i == 0 and j == 0:
                continue
            k = i + j
            if k < r + s:
                less = S[k].index(a[i] + b[j])
                g = 2 * less + dc[k] - da[i] - db[j]
            else:
                g = 0
            if i > 0 and dp[i - 1][j] + g < dp[i][j]:
                dp[i][j] = dp[i - 1][j] + g
            if j > 0 and dp[i][j - 1] + g < dp[i][j]:
                dp[i][j] = dp[i][j - 1] + g
    return dp[r][s]


def verify_theorem_2():
    # 2a. Exhaustive ternary check for (r, s) in {(3, 3), (3, 4), (4, 3), (4, 4)} with D_A <= 1
    exhaustive_pairs = 0
    for r, s in ((3, 3), (3, 4), (4, 3), (4, 4)):
        a_list = []
        for a in itertools.product((0, 1, 2), repeat=r + 1):
            da = _int_hull_defects(a)
            if sum(da) <= 1:
                a_list.append((a, da))
        b_list = [(b, _int_hull_defects(b)) for b in itertools.product((0, 1, 2), repeat=s + 1)]
        for a, da in a_list:
            for b, db in b_list:
                assert _min_path_gain_int(r, s, a, b, da, db) >= 0
                exhaustive_pairs += 1
    assert exhaustive_pairs == 53460

    # 2b. Signed/fractional/heavy-tie stress check up to r, s <= 8 with D_A <= 1
    rng = random.Random(987654)
    for _ in range(1500):
        r = rng.randint(2, 8)
        s = rng.randint(1, 8)
        # Construct convex base for a and lift one arbitrary interior index i0
        slope = rng.randint(-6, 4)
        a = [0]
        for _ in range(r):
            a.append(a[-1] + slope)
            slope += rng.randint(0, 4)
        i0 = rng.randint(1, r - 1)
        a[i0] = (a[i0 - 1] + a[i0 + 1]) // 2 + rng.randint(1, 10)
        _, ja, _ = lower_hull_with_contacts(a)
        assert (r + 1) - len(ja) <= 1
        b = [rng.randint(-12, 12) for _ in range(s + 1)]
        min_g, *_ = min_monotone_path_gain(r, s, a, b)
        assert min_g >= 0

    # 2c. Explicit 2D consecutive-row geometric verification at coprime (r, s) = (4, 5)
    # Both A and B miss their left & right hull endpoints on interior rows!
    A = set()
    for y in range(5):  # r = 4 (5 rows)
        for x in range(y, y + 6):
            A.add((x, y))
    A.remove((2, 2))    # missing left endpoint at y = 2
    A.remove((7, 2))    # missing right endpoint at y = 2

    B = set()
    for y in range(6):  # s = 5 (6 rows)
        for x in range(y, y + 7):
            B.add((x, y))
    for y in (1, 2, 3, 4):
        B.remove((y, y))          # missing ALL 4 intermediate left endpoints!
        B.remove((y + 6, y))      # missing ALL 4 intermediate right endpoints!

    C = {(ax + bx, ay + by) for (ax, ay) in A for (bx, by) in B}

    def tau_2d(pts):
        pts_sorted = sorted(pts)
        def half_hull(seq):
            st = []
            for p in seq:
                while len(st) >= 2 and (
                    (st[-1][0] - st[-2][0]) * (p[1] - st[-2][1])
                    - (st[-1][1] - st[-2][1]) * (p[0] - st[-2][0])
                    < 0
                ):
                    st.pop()
                st.append(p)
            return st
        lo = half_hull(pts_sorted)
        hi = half_hull(list(reversed(pts_sorted)))
        bnd = set(lo) | set(hi)
        return 2 * len(pts) - len(bnd) - 2

    tau_a, tau_b, tau_c = tau_2d(A), tau_2d(B), tau_2d(C)
    dir_rhs = (1 + Fraction(5, 4)) * tau_a + (1 + Fraction(4, 5)) * tau_b
    assert Fraction(tau_c) >= dir_rhs


def verify_theorem_3():
    # 3a. Exact periodic-ramp equality Phi_{pd, qd} = 0 across commensurable (pd, qd)
    for d in (2, 3, 4, 5):
        h = list(range(d)) + [0]
        for p, q in ((1, 1), (1, 2), (1, 3), (2, 3), (3, 4)):
            a = h[:-1] * p + [0]
            b = h[:-1] * q + [0]
            assert eval_phi(p * d, q * d, a, b) == 0

    # 3b. Local-to-global arch-rectangle gain monotonicity G_{i,j}(a,b) >= G_{ti,tj}(a^(u), b^(v))
    rng = random.Random(13579)
    for _ in range(250):
        r, s = rng.randint(3, 6), rng.randint(3, 6)
        a = [rng.randint(-8, 8) for _ in range(r + 1)]
        b = [rng.randint(-8, 8) for _ in range(s + 1)]
        _, G_glob, _, ja, _, _, jb, _, *_ = min_monotone_path_gain(r, s, a, b)
        for u in range(len(ja) - 1):
            i0, i1 = ja[u], ja[u + 1]
            for v in range(len(jb) - 1):
                j0, j1 = jb[v], jb[v + 1]
                au = a[i0 : i1 + 1]
                bv = b[j0 : j1 + 1]
                ru, sv = i1 - i0, j1 - j0
                _, G_loc, *_ = min_monotone_path_gain(ru, sv, au, bv)
                for ti in range(ru + 1):
                    for tj in range(sv + 1):
                        if 0 < ti + tj < ru + sv:
                            assert G_glob[i0 + ti][j0 + tj] >= G_loc[ti][tj]

    # 3c. Explicit LP dual certificate (u, v) on (r, s) = (4, 6) where u_4 != 0 is forced
    a46 = [0, 1, 2, 3, 0]
    b46 = [0, 1, 2, 3, 0, 5, 8]
    u = [Fraction(0), Fraction(2, 3), Fraction(4, 3), Fraction(4, 3), Fraction(-2, 3)]
    v = [Fraction(0), Fraction(2, 3), Fraction(4, 3), Fraction(2), Fraction(0), Fraction(0), Fraction(0)]
    assert u[0] * Fraction(1, 2) + sum(u[1:4]) + u[4] * Fraction(1, 2) == 3
    assert v[0] * Fraction(1, 2) + sum(v[1:6]) + v[6] * Fraction(1, 2) == 4
    _, _, _, _, _, _, _, _, _, _, dc46, S46 = min_monotone_path_gain(4, 6, a46, b46)
    sum_dc46 = sum(dc46)
    for east_steps in itertools.combinations(range(10), 4):
        east_set = set(east_steps)
        ci = cj = 0
        vs = [0] * 5
        hs = [0] * 7
        less_sum = 0
        for st in range(10):
            if st in east_set:
                hs[cj] += 1
                ci += 1
            else:
                vs[ci] += 1
                cj += 1
            if ci + cj < 10:
                less_sum += S46[ci + cj].index(Fraction(a46[ci] + b46[cj]))
        score_uv = Fraction(3 + 4) + sum(vs[i] * u[i] for i in range(5)) + sum(hs[j] * v[j] for j in range(7))
        assert score_uv <= sum_dc46 + 2 * less_sum

    # 3d. Counterexample at (10, 10) refuting the NW/SE directional-minima cap
    tent = [0, 1, 3, 7, 15, 31, 15, 7, 3, 1, 0]
    true_phi = eval_phi(10, 10, tent, tent)
    assert true_phi == 28  # strictly positive!

    W10 = bresenham_weights_closed(10, 10)
    _, _, _, ja10, _, _, jb10, _, _, _, dc10, _ = min_monotone_path_gain(10, 10, tent, tent)
    da10 = 11 - len(ja10)
    db10 = 11 - len(jb10)
    nw_se_less_term = Fraction(0)
    for (i, j), wij in W10.items():
        k = i + j
        val = tent[i] + tent[j]
        left_vals = [tent[ip] + tent[k - ip] for ip in range(max(0, k - 10), i)]
        right_vals = [tent[ip] + tent[k - ip] for ip in range(i + 1, min(10, k) + 1)]
        cands = set()
        if left_vals and min(left_vals) < val:
            cands.add(min(left_vals))
        if right_vals and min(right_vals) < val:
            cands.add(min(right_vals))
        nw_se_less_term += Fraction(wij, 100) * len(cands)
    capped_phi = Fraction(sum(dc10)) + nw_se_less_term - 2 * da10 - 2 * db10
    assert capped_phi == -4  # strictly negative (-4 < 0)!


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    print("All exact checks for single-defect-and-slope-excess passed.")
