"""Rigorous (ball-arithmetic) enclosure of the Wronskian W_l(w) on a disc of w (Claude, r19 gate T2). PROTOTYPE.

Same equation as wronski_mp.py:  A y'' + B y' + C y = 0 (polynomial coefficients; A = Pd*Delta).
Series at the horizon (regular singular point, exponent 0) and at ordinary points, each truncated after
c_0..c_{n_max}; tails bounded by a geometric majorant (see bound_tail_*). All arithmetic in Arb balls
(python-flint), w is an acb ball, so the result encloses W for every w in the ball.

Horizon data (roots, kappas, H, q) are computed from EXACT rationals for rational radii (the r19 instance),
so no floating input enters except through the ball w itself.
"""
from fractions import Fraction as F
from flint import acb, arb, ctx
import time

ctx.prec = 256


def A_(x):
    return acb(arb(x)) if not isinstance(x, acb) else x


def frac_arb(fr):
    return arb(fr.numerator) / arb(fr.denominator)


# ---------- exact polynomial algebra with Fractions (highest degree first) ----------
def p_from_roots(rts):
    p = [F(1)]
    for r in rts:
        q = [F(0)] * (len(p) + 1)
        for i, c in enumerate(p):
            q[i] += c
            q[i + 1] -= c * r
        p = q
    return p


def p_add(a, b):
    n = max(len(a), len(b))
    a = [F(0)] * (n - len(a)) + list(a)
    b = [F(0)] * (n - len(b)) + list(b)
    return [x + y for x, y in zip(a, b)]


def p_mul(a, b):
    o = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            o[i + j] += x * y
    return o


def p_sc(a, s):
    return [x * s for x in a]


def p_der(a):
    n = len(a) - 1
    return [a[i] * (n - i) for i in range(n)]


def p_div(num, den):
    num = list(num)
    out = []
    while len(num) >= len(den):
        c = num[0] / den[0]
        out.append(c)
        for i in range(len(den)):
            num[i] -= c * den[i]
        num.pop(0)
    return out, num


def p_ev(a, x):
    v = 0
    for c in a:
        v = v * x + c
    return v


class Instance:
    """Exact rational data for radii rm<rp<rc (r0 = -(rm+rp+rc))."""

    def __init__(self, rm, rp, rc):
        rm, rp, rc = F(rm), F(rp), F(rc)
        r0 = -(rm + rp + rc)
        self.rm, self.rp, self.rc, self.r0 = rm, rp, rc, r0
        rr = [rm, rp, rc, r0]
        e2 = sum(rr[i] * rr[j] for i in range(4) for j in range(i + 1, 4))
        L3 = -1 / e2
        self.c = -L3
        self.Delta = p_sc(p_from_roots(rr), self.c)
        dD = p_der(self.Delta)
        self.kp = abs(p_ev(dD, rp)) / (2 * rp ** 2)
        self.kc = abs(p_ev(dD, rc)) / (2 * rc ** 2)
        self.km = abs(p_ev(dD, rm)) / (2 * rm ** 2)
        Dp, rem = p_div(self.Delta, [F(1), -rp]); assert all(x == 0 for x in rem)
        Dc, rem = p_div(self.Delta, [F(1), -rc]); assert all(x == 0 for x in rem)
        self.H = p_add(p_sc(Dp, 1 / (2 * self.kp)), p_sc(Dc, 1 / (2 * self.kc)))
        N = p_add([F(1), 0, 0, 0, 0], p_sc(p_mul(self.H, self.H), -1))
        q, rem = p_div(N, p_from_roots([rp, rc])); assert all(x == 0 for x in rem)
        self.q = q
        self.Pd = p_sc(p_from_roots([rm, r0]), self.c)
        self.sing = [rm, rp, rc, r0]

    def eq_polys(self, ell):
        """exact pieces: A, B = B0 + w*B1, C = C0 + w*C1 + w^2*C2 (B1, C1 carry the factor -i)."""
        dD, dH = p_der(self.Delta), p_der(self.H)
        L = ell * (ell + 1)
        A = p_mul(self.Pd, self.Delta)
        B0 = p_mul(self.Pd, dD)
        B1 = p_sc(p_mul(self.Pd, self.H), F(-2))      # times i
        C0 = p_sc(self.Pd, F(-L))
        C1 = p_sc(p_mul(self.Pd, dH), F(-1))          # times i
        C2 = self.q
        return A, B0, B1, C0, C1, C2


def shift_exact(p, x0):
    """lowest-first coefficients of p(x0+x), exact."""
    n = len(p) - 1
    low = list(reversed(p))
    from math import comb
    return [sum(low[j] * comb(j, k) * x0 ** (j - k) for j in range(k, n + 1)) for k in range(n + 1)]


def ball_coeffs(inst, ell, w, x0):
    """acb lowest-first coefficient lists a, b, c of A, B, C at center x0 (Fraction)."""
    A, B0, B1, C0, C1, C2 = inst.eq_polys(ell)
    I = acb(0, 1)
    sa = [acb(frac_arb(v)) for v in shift_exact(A, x0)]
    sB0, sB1 = shift_exact(B0, x0), shift_exact(B1, x0)
    sC0, sC1, sC2 = shift_exact(C0, x0), shift_exact(C1, x0), shift_exact(C2, x0)
    nb = max(len(sB0), len(sB1))
    sB0 += [F(0)] * (nb - len(sB0)); sB1 += [F(0)] * (nb - len(sB1))
    sb = [acb(frac_arb(u)) + I * w * acb(frac_arb(v)) for u, v in zip(sB0, sB1)]
    nc = max(len(sC0), len(sC1), len(sC2))
    sC0 += [F(0)] * (nc - len(sC0)); sC1 += [F(0)] * (nc - len(sC1)); sC2 += [F(0)] * (nc - len(sC2))
    w2 = w * w
    sc = [acb(frac_arb(u)) + I * w * acb(frac_arb(v)) + w2 * acb(frac_arb(t)) for u, v, t in zip(sC0, sC1, sC2)]
    return sa, sb, sc


def up(z):
    """rigorous upper bound (arb) of |z|."""
    return z.abs_upper() if isinstance(z, acb) else abs(z).upper()


def find_rho(betas, lo, hi):
    """largest-ish rho in [lo,hi] (floats) with sum betas[m] rho^m <= 1, verified in arb."""
    bf = [float(b.upper().mid()) if hasattr(b, 'mid') else float(b) for b in betas]
    g = lambda r: sum(b * r ** (m + 1) for m, b in enumerate(bf))
    if g(lo) > 1:
        return None
    a, b = lo, hi
    for _ in range(60):
        mid = (a + b) / 2
        (a, b) = (mid, b) if g(mid) <= 1 else (a, mid)
    rho = arb(a * 0.999)
    G = sum(betas[m] * rho ** (m + 1) for m in range(len(betas)))
    if not (G.upper() <= 1):
        return None
    return rho


def tail_bounds(co, betas, h, start):
    """|c_j| <= K rho^-j for j >= start (majorant), tails of sum c_j h^j and sum j c_j h^{j-1} for j >= len(co)."""
    n = len(co)
    habs = up(h)
    rho = find_rho(betas, float(habs.mid()) * 1.0001, 50.0)
    if rho is None or not (habs < rho):
        raise RuntimeError("majorant failed: step too large")
    K = max((up(co[j]) * rho ** j for j in range(n)), key=lambda t: float(t.mid()))
    # make sure K covers all computed coefficients (take arb max by union upper)
    for j in range(n):
        v = up(co[j]) * rho ** j
        if v > K:
            K = v
    q = habs / rho
    t0 = K * q ** n / (1 - q)
    t1 = (K / habs) * q ** n * (n - (n - 1) * q) / (1 - q) ** 2
    return t0.upper(), t1.upper()


def series_singular(a, b, c, nmax):
    """exponent-0 Frobenius series at a regular singular point (a[0]=0), c_0=1. Returns coeffs and betas."""
    co = [acb(1)]
    for n in range(0, nmax):
        s = acb(0)
        for k in range(1, len(a)):
            j = n - k + 2
            if 0 <= j <= n:
                s += a[k] * (j * (j - 1)) * co[j]
        for k in range(1, len(b)):
            j = n - k + 1
            if 0 <= j <= n:
                s += b[k] * j * co[j]
        for k in range(len(c)):
            j = n - k
            if 0 <= j <= n:
                s += c[k] * co[j]
        co.append(-s / ((n + 1) * (a[1] * n + b[0])))
    N = nmax  # recurrence for c_{n+1} with n >= N
    den = up(a[1]) * 0  # placeholder
    a1 = a[1].abs_lower(); b0 = up(b[0])
    D = arb(N) * a1 - b0
    assert D > 0
    M = max(len(a) - 1, len(b), len(c) + 1)
    betas = []
    for m in range(1, M + 1):
        am = up(a[m + 1]) if m + 1 < len(a) else arb(0)
        bm = up(b[m]) if m < len(b) else arb(0)
        cm = up(c[m - 1]) if m - 1 < len(c) else arb(0)
        betas.append(((am * N + bm + cm / (N + 1)) / D).upper())
    return co, betas


def series_ordinary(a, b, c, y0, dy0, nmax):
    co = [y0, dy0]
    a0 = a[0]
    for n in range(0, nmax - 1):
        s = acb(0)
        for k in range(1, len(a)):
            j = n - k + 2
            if j >= 0:
                s += a[k] * (j * (j - 1)) * co[j]
        for k in range(len(b)):
            j = n - k + 1
            if j >= 0:
                s += b[k] * j * co[j]
        for k in range(len(c)):
            j = n - k
            if j >= 0:
                s += c[k] * co[j]
        co.append(-s / (a0 * ((n + 2) * (n + 1))))
    N = nmax - 1
    a0l = a0.abs_lower()
    assert a0l > 0
    M = max(len(a) - 1, len(b), len(c) + 1)
    betas = []
    for m in range(1, M + 1):
        am = up(a[m]) if m < len(a) else arb(0)
        bm = up(b[m - 1]) if m - 1 < len(b) else arb(0)
        cm = up(c[m - 2]) if 0 <= m - 2 < len(c) else arb(0)
        betas.append(((am + bm / (N + 1) + cm / ((N + 1) * (N + 2))) / a0l).upper())
    return co, betas


def ev_with_tail(co, betas, h):
    y = acb(0); dy = acb(0)
    for k in range(len(co) - 1, -1, -1):
        y = y * h + co[k]
    for k in range(len(co) - 1, 0, -1):
        dy = dy * h + k * co[k]
    t0, t1 = tail_bounds(co, betas, h, 0)
    y += acb(arb(0, t0), arb(0, t0))
    dy += acb(arb(0, t1), arb(0, t1))
    return y, dy


def march(inst, ell, w, r, y, dy, r_end, frac, nmax):
    while r != r_end:
        a, b, c = ball_coeffs(inst, ell, w, r)
        # transfer matrix from exact basis data (avoids the wrapping effect of propagating balls)
        co1, be1 = series_ordinary(a, b, c, acb(1), acb(0), nmax)
        co2, be2 = series_ordinary(a, b, c, acb(0), acb(1), nmax)
        rho = find_rho(be1, 1e-12, 50.0)
        hmax = F(int(float(rho.mid()) * float(frac) * 2 ** 20), 2 ** 20)  # step = frac * majorant radius (dyadic)
        h = min(hmax, abs(r_end - r)) * (1 if r_end > r else -1)
        hb = acb(frac_arb(h))
        u1, du1 = ev_with_tail(co1, be1, hb)
        u2, du2 = ev_with_tail(co2, be2, hb)
        y, dy = u1 * y + u2 * dy, du1 * y + du2 * dy
        r = r + h
    return y, dy


def wronskian_ball(inst, ell, w, rmatch=F(3, 2), x0L=F(1, 100), x0R=F(1, 10), frac=F(3, 5), nmax=150):
    a, b, c = ball_coeffs(inst, ell, w, inst.rp)
    co, betas = series_singular(a, b, c, nmax)
    yL, dyL = ev_with_tail(co, betas, acb(frac_arb(x0L)))
    yL, dyL = march(inst, ell, w, inst.rp + x0L, yL, dyL, rmatch, frac, nmax)
    a, b, c = ball_coeffs(inst, ell, w, inst.rc)
    co, betas = series_singular(a, b, c, nmax)
    yR, dyR = ev_with_tail(co, betas, acb(frac_arb(-x0R)))
    yR, dyR = march(inst, ell, w, inst.rc - x0R, yR, dyR, rmatch, frac, nmax)
    return yL * dyR - dyL * yR


if __name__ == "__main__":
    import sys
    inst = Instance(F(19, 20), 1, 2)
    km = frac_arb(inst.km)
    # sanity: W at a known float QNM should contain 0; at a generic point not.
    for ell, s in [(0, (0, -0.899650970636)), (1, (12.4767813936, -2.56598763115)), (0, (3.0, -0.6))]:
        w = acb(arb(s[0]), arb(s[1])) * km
        t = time.time()
        W = wronskian_ball(inst, ell, w)
        print(ell, s, "W =", W.mid().str(8), "rad", W.rad().str(3), f"{time.time()-t:.2f}s", "contains 0:", W.contains(0) if hasattr(W, 'contains') else None, flush=True)


def wronskian_const(inst, ell, w, rmatch, **kw):
    """Delta * P^2 * W_y at rmatch: independent of rmatch (P = (r-r+)^a (rc-r)^b, a=-iw/2k+, b=-iw/2kc)."""
    Wy = wronskian_ball(inst, ell, w, rmatch=rmatch, **kw)
    I = acb(0, 1)
    a = -I * w / (2 * frac_arb(inst.kp))
    b = -I * w / (2 * frac_arb(inst.kc))
    x1 = frac_arb(rmatch - inst.rp); x2 = frac_arb(inst.rc - rmatch)
    P2 = (2 * a * acb(x1.log())).exp() * (2 * b * acb(x2.log())).exp()
    De = frac_arb(p_ev(inst.Delta, rmatch))
    return De * P2 * Wy
