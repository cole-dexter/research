#!/usr/bin/env python3
"""Exact standard-library checks for canonical-slice-and-envelope.md."""

import random


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def convex_hull_ccw(pts):
    pts = sorted(set(pts))
    if len(pts) < 3:
        return pts
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0:
            up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]


def tau_exact(pts):
    pts = sorted(set(pts))
    if len(pts) < 3:
        return -1
    if all(cross(pts[0], pts[1], p) == 0 for p in pts[2:]):
        return -1
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) < 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) < 0:
            up.pop()
        up.append(p)
    bnd = set(lo) | set(up)
    return 2 * len(pts) - len(bnd) - 2


def poly_area_2x(h):
    n = len(h)
    return abs(sum(h[i][0] * h[(i + 1) % n][1] - h[(i + 1) % n][0] * h[i][1] for i in range(n)))


def lower_hull_vals(arr):
    n = len(arr) - 1
    pts = [(i, arr[i]) for i in range(n + 1)]
    st = []
    for p in pts:
        while len(st) >= 2 and cross(st[-2], st[-1], p) <= 0:
            st.pop()
        st.append(p)
    out = []
    idx = 0
    for i in range(n + 1):
        while idx + 1 < len(st) and st[idx + 1][0] < i:
            idx += 1
        if st[idx][0] == i:
            out.append((st[idx][1], 1))
        else:
            x1, y1 = st[idx]
            x2, y2 = st[idx + 1]
            dx = x2 - x1
            num = y1 * dx + (y2 - y1) * (i - x1)
            out.append((num, dx))
    return out


def bresenham_int_weights(r, s):
    w = [[0] * (s + 1) for _ in range(r + 1)]
    for oa in range(s):
        for ob in range(r):
            for tie in (0, 1):
                evs = [(i * s + oa, 0 if tie == 0 else 1, 0) for i in range(r)] + [
                    (j * r + ob, 1 if tie == 0 else 0, 1) for j in range(s)
                ]
                evs.sort()
                ci, cj = 0, 0
                for _, _, kd in evs:
                    if kd == 0:
                        ci += 1
                    else:
                        cj += 1
                    if ci + cj < r + s:
                        w[ci][cj] += 1
    return w


def check_spike_counterexample():
    # B = conv{(0,0),(1,0),(2,5)} cap Z^2, A = 2*conv(B) cap Z^2
    b_pts = [
        (x, y)
        for x in range(3)
        for y in range(6)
        if y >= 0 and 5 * x - 2 * y >= 0 and 5 * x - y <= 5
    ]
    a_pts = [
        (x, y)
        for x in range(5)
        for y in range(11)
        if y >= 0 and 5 * x - 2 * y >= 0 and 5 * x - y <= 10
    ]
    c_pts = sorted({(a[0] + b[0], a[1] + b[1]) for a in a_pts for b in b_pts})
    ta, tb, tc = tau_exact(a_pts), tau_exact(b_pts), tau_exact(c_pts)
    assert (ta, tb, tc) == (20, 5, 45), (ta, tb, tc)

    # Horizontal slice u = (0, 1) has r = 8, s = 3 and fails fixed-direction bound:
    r_y = len({y for _, y in a_pts}) - 1
    s_y = len({y for _, y in b_pts}) - 1
    assert (r_y, s_y) == (8, 3)
    assert r_y * s_y * (tc - ta - tb) < s_y * s_y * ta + r_y * r_y * tb

    # Vertical slice u* = (1, 0) minimizes r_u * s_u (4 * 2 = 8) and attains equality:
    r_x = len({x for x, _ in a_pts}) - 1
    s_x = len({x for x, _ in b_pts}) - 1
    assert (r_x, s_x) == (4, 2)
    assert r_x * s_x * (tc - ta - tb) == s_x * s_x * ta + r_x * r_x * tb


def check_knothe_mixed_area():
    rng = random.Random(20261202)
    for _ in range(300):
        p = convex_hull_ccw([(rng.randint(-20, 20), rng.randint(-20, 20)) for _ in range(5)])
        q = convex_hull_ccw([(rng.randint(-20, 20), rng.randint(-20, 20)) for _ in range(5)])
        ap2, aq2 = poly_area_2x(p), poly_area_2x(q)
        if ap2 == 0 or aq2 == 0:
            continue
        pq = convex_hull_ccw([(a[0] + b[0], a[1] + b[1]) for a in p for b in q])
        apq2 = poly_area_2x(pq)
        two_v_2x = apq2 - ap2 - aq2  # equals 4 * V(P, Q)
        for ux, uy in [(1, 0), (0, 1), (1, 1), (2, -3), (-5, 2)]:
            wp = max(ux * x + uy * y for x, y in p) - min(ux * x + uy * y for x, y in p)
            wq = max(ux * x + uy * y for x, y in q) - min(ux * x + uy * y for x, y in q)
            # Verify w_q/w_p * (2 area P) + w_p/w_q * (2 area Q) <= 4 V(P, Q)
            assert wq * wq * ap2 + wp * wp * aq2 <= wp * wq * two_v_2x


def check_1d_envelope_lemma():
    # 1. Verify reflection symmetry W_{r-i, s-j} == W_{i, j} and exact extremizer family
    for n in range(2, 8):
        w = bresenham_int_weights(n, n)
        for i in range(n + 1):
            for j in range(n + 1):
                if 0 < i + j < 2 * n:
                    assert w[i][j] == w[n - i][n - j]
        a = [0] + [(1 << m) - 1 for m in range(1, n)] + [0]
        b = list(a)
        s_sets = [sorted({a[i] + b[j] for i in range(n + 1) for j in range(n + 1) if i + j == k}) for k in range(2 * n + 1)]
        cmin = [s_sets[k][0] for k in range(2 * n + 1)]
        uc = lower_hull_vals(cmin)
        lhs = 0
        for k in range(1, 2 * n):
            if cmin[k] * uc[k][1] > uc[k][0]:
                lhs += 2 * n * n
        for i in range(n + 1):
            for j in range(n + 1):
                k = i + j
                if 0 < k < 2 * n and w[i][j] > 0:
                    less = sum(1 for z in s_sets[k] if z < a[i] + b[j])
                    lhs += 2 * w[i][j] * less
        rhs = 2 * n * (2 * n) * (n - 1) + 2 * n * (2 * n) * (n - 1)
        assert lhs == rhs, (n, lhs, rhs)



if __name__ == "__main__":
    check_spike_counterexample()
    check_knothe_mixed_area()
    check_1d_envelope_lemma()
    print("Verified the skipped-row example, mixed-area examples and dyadic arch controls.")
