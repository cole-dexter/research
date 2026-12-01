"""Audit-own Taylor models in the frequency for the radial Wronskian (independent implementation).

A TM is (p, e): p an acb_poly in s (w = wc + tau*s, |s| <= 1) of length <= K, e >= 0, meaning
   f(s) = p(s) + g(s),  g analytic on |s|<=1 with l1-norm (sum of |Taylor coeffs|) <= e.
The set of such f with ||f|| = sum |coeffs| is a Banach algebra (Wiener algebra), sup|f| <= ||f||.
Series in the radial variable: Frobenius at r=1, r=2 and Taylor steps at ordinary points, with the same
majorant induction as rig.py but in this algebra. Each ordinary step is done as a transfer matrix
(two fresh series from data (1,0),(0,1)) so that the remainder is amplified only by honest matrix norms.
Normalisation: yL has c_0 = (1+2e_+) = 1 - i om/kappa_+  (removes the pole at om = -i kappa_+); yR(2)=1.
So Wt(w) = (1 - i w km/kp) * W(w): same zeros in Im w > -kp/km, analytic for Im w > -2 kp/km = -1.7366.
"""
import os, math
from fractions import Fraction as Fr
from flint import arb, acb, acb_poly, fmpq, ctx
import rig
from rig import PATH_L, PATH_R, I

def up(x): return x.abs_upper()

class TM:
    K = 24
    __slots__ = ('p', 'e')
    def __init__(self, p, e=None):
        e = arb(0) if e is None else e
        if p.length() > TM.K:
            hi = p.right_shift(TM.K)
            for c in hi.coeffs(): e = e + up(c)
            p = p.truncate(TM.K)
        self.p = p; self.e = e.upper() if not e.is_exact() else e
    def norm(self):
        s = self.e
        for c in self.p.coeffs(): s = s + up(c)
        return s.upper()
    def pnorm(self):
        s = arb(0)
        for c in self.p.coeffs(): s = s + up(c)
        return s.upper()
    def __add__(self, o): return TM(self.p + o.p, self.e + o.e)
    def __sub__(self, o): return TM(self.p - o.p, self.e + o.e)
    def __mul__(self, o):
        e = self.e * o.pnorm() + o.e * self.pnorm() + self.e * o.e
        return TM(self.p * o.p, e)

def const(c): return TM(acb_poly([acb(c)]))

def coefs(st, wc, tau, L):
    """ODE coefficient lists as (acb_poly in s, norm).  B_j = B0 - 2i w B1 ; C_j = w^2 C2 - i w C1 - L C0, w = wc + tau s."""
    B = []; C = []
    for j in range(6):
        c0 = st.B0[j] - 2 * I * wc * st.B1[j]; c1 = -2 * I * st.B1[j] * tau
        B.append((c0, c1))
    for j in range(5):
        c0 = wc * wc * st.C2[j] - I * wc * st.C1[j] - L * st.C0[j]
        c1 = (2 * wc * st.C2[j] - I * st.C1[j]) * tau
        c2 = acb(st.C2[j]) * tau * tau
        C.append((c0, c1, c2))
    return B, C

def _finish(P, E, N, M, st, x):
    xa = arb(fmpq(x.numerator, x.denominator)); ax = abs(xa)
    th = ax / st.rho_arb
    assert th < 1
    tv = M * th ** (N + 1) / (1 - th)
    td = M / ax * th ** (N + 1) * ((N + 1) / (1 - th) + th / (1 - th) ** 2)
    y = acb_poly([]); dy = acb_poly([]); ey = arb(0); edy = arb(0)
    for k in range(N, -1, -1):
        y = y * xa + P[k]; ey = ey * ax + E[k]
    for k in range(N, 0, -1):
        dy = dy * xa + P[k] * k; edy = edy * ax + E[k] * k
    return TM(y, ey + tv), TM(dy, edy + td), tv, td

def _pn(p):
    s = arb(0)
    for c in p.coeffs(): s = s + up(c)
    return s

def series_ord(st, x, B, C, y0, dy0, N):
    """coefficients c_0..c_N (polys P, remainder bounds E) of the solution with data (y0, dy0) (acb scalars)."""
    A = st.A; A0 = A[0]
    P = [acb_poly([acb(y0)]), acb_poly([acb(dy0)])]; E = [arb(0), arb(0)]
    K = TM.K
    for n in range(0, N - 1):
        S = acb_poly([]); eS = arb(0)
        for m in range(0, 6):
            k = n + 1 - m
            if k < 0: break
            f = n + 1 - m
            g0 = B[m][0] * f + A[m + 1] * (f * (n - m)); g1 = B[m][1] * f; g2 = None
            if m >= 1:
                g0 = g0 + C[m - 1][0]; g1 = g1 + C[m - 1][1]; g2 = C[m - 1][2]
            G = acb_poly([g0, g1] if g2 is None else [g0, g1, g2])
            S = S + G * P[k]
            if not E[k].is_zero():
                gn = up(g0) + up(g1) + (up(g2) if g2 is not None else 0)
                eS = eS + gn * E[k]
        den = -1 / (A0 * ((n + 2) * (n + 1)))
        if S.length() > K:
            for c in S.right_shift(K).coeffs(): eS = eS + up(c)
            S = S.truncate(K)
        P.append(S * den); E.append((eS * abs(den)).upper())
    return P, E

def step_matrix(st, x, wc, tau, L, Nmin=40):
    rho = st.rho_arb
    B, C = coefs(st, wc, tau, L)
    SB = sum(((up(B[j][0]) + up(B[j][1])) * rho ** (j + 1) for j in range(6)), arb(0)) / st.lead0
    SC = sum(((up(C[j][0]) + up(C[j][1]) + up(C[j][2])) * rho ** (j + 2) for j in range(5)), arb(0)) / st.lead0
    N = Nmin
    while not (st.SA + SB / (N + 1) + SC / ((N + 1) * N) < 1):
        N += 8
        if N > 20000: raise RuntimeError('N too large')
    tol = arb(2) ** (-(ctx.prec // 2))
    while True:
        out = []; ok = True
        for (y0, dy0) in ((1, 0), (0, 1)):
            P, E = series_ord(st, x, B, C, y0, dy0, N)
            M = arb(0)
            for k in range(N - 5, N + 1):
                M = M.max((_pn(P[k]) + E[k]) * rho ** k)
            y, dy, tv, td = _finish(P, E, N, M.upper(), st, x)
            if not (tv + td < tol): ok = False; break
            out.append((y, dy))
        if ok: return out, N
        N += 24
        if N > 8000: raise RuntimeError('tail not small')

def frob(st, x, wc, tau, L, left, Nmin=30):
    """Frobenius exponent-0 solution at the horizon; c_0 = (1+2e) if left (pole removal) else 1."""
    Ah = st.Ah; A0 = Ah[0]; rho = st.rho_arb
    B, C = coefs(st, wc, tau, L)
    e0 = B[0][0] / A0 - 1; e1 = B[0][1] / A0          # 2e = e0 + e1 s
    g = (-(e0.real)).upper()
    if g < 0: g = arb(0)
    gp = (g + up(e1)).upper()
    SB = sum(((up(B[j][0]) + up(B[j][1])) * rho ** j for j in range(1, 6)), arb(0)) / st.lead0
    SC = sum(((up(C[j - 1][0]) + up(C[j - 1][1]) + up(C[j - 1][2])) * rho ** j for j in range(1, 6)), arb(0)) / st.lead0
    def qstar(n):
        if not (n > gp): return arb(2)
        return n / (n - gp) * (st.SA + SB / n + SC / (n * n))
    N = Nmin
    while not (qstar(N + 1) < 1):
        N += 8
        if N > 20000: raise RuntimeError('N too large')
    K = TM.K
    def invdiv(n):
        """TM of 1/(n + e0 + e1 s): geometric series; needs |n+e0| > |e1|."""
        z = n + e0; az = z.abs_lower(); a1 = up(e1)
        assert az > a1, 'Frobenius divisor too close to a pole'
        co = []; t = 1 / z; r = -e1 / z
        for k in range(K):
            co.append(t); t = t * r
        q = a1 / az
        return TM(acb_poly(co), (q ** K / (az - a1)).upper())
    c0 = TM(acb_poly([1 + e0, e1])) if left else const(1)
    cs = [c0]
    tol = arb(2) ** (-(ctx.prec // 2))
    def extend(upto):
        for n in range(len(cs), upto + 1):
            S = const(0)
            for j in range(1, 6):
                k = n - j
                if k < 0: break
                h0 = Ah[j] * ((n - j) * (n - j - 1)) + B[j][0] * (n - j) + C[j - 1][0]
                h1 = B[j][1] * (n - j) + C[j - 1][1]; h2 = C[j - 1][2]
                Hn = up(h0) + up(h1) + up(h2)
                S = S + TM(acb_poly([h0, h1, h2]) * cs[k].p, cs[k].e * Hn)
            sc = -1 / (A0 * n)
            S = TM(S.p * sc, S.e * abs(sc))
            if left and n == 1:
                cs.append(S)                 # (1+2e) cancels exactly: c_1 = -H_1(1) c_0 / (A0 (1+2e)), c_0 = (1+2e)
                # note: S was computed with c_0=(1+2e); the true c_1 uses c_0/(1+2e)=1, so recompute with 1:
                h0 = B[1][0] * 0 + C[0][0]; h1 = C[0][1]; h2 = C[0][2]
                cs[-1] = TM(acb_poly([h0, h1, h2]) * sc)
            else:
                cs.append(S * invdiv(n))
    while True:
        extend(N)
        M = arb(0)
        for k in range(max(N - 4, 0), N + 1):
            M = M.max(cs[k].norm() * rho ** k)
        y, dy, tv, td = _finish([c.p for c in cs], [c.e for c in cs], N, M.upper(), st, x)
        if tv + td < tol: return y, dy, N
        N += 24
        if N > 8000: raise RuntimeError('tail not small')

def solve(path, wc, tau, L, left, info=None):
    st, x = path[0]
    y, dy, N = frob(st, x, wc, tau, L, left)
    if info is not None: info.append(N)
    for st, x in path[1:]:
        (u1, du1), (u2, du2) = (m for m in step_matrix(st, x, wc, tau, L)[0])
        y, dy = u1 * y + u2 * dy, du1 * y + du2 * dy
    return y, dy

def W_tm(l, wc, tau, K=24, info=None):
    """TM of Wt(wc + tau s) = (1 - i w km/kp) (yL yR' - yL' yR)(r=29/20), |s|<=1. wc: acb with exact midpoint, tau: arb exact."""
    TM.K = K
    L = l * (l + 1)
    yl, dyl = solve(PATH_L, wc, tau, L, True, info)
    yr, dyr = solve(PATH_R, wc, tau, L, False, info)
    return yl * dyr - dyl * yr

if __name__ == '__main__':
    import time, sys
    ctx.prec = 256
    for (l, wc, tau, K) in [(0, acb(0), arb('0.4'), 24), (1, acb(5, '-0.36'), arb('0.25'), 24), (2, acb(20, '-0.36'), arb('0.25'), 24), (9, acb(100, '-0.36'), arb('0.25'), 24)]:
        t = time.time(); W = W_tm(l, wc, tau, K)
        c = W.p.coeffs()
        print(l, wc.str(6), 'tau', tau.str(4), 'K', K, 'p0', c[0].str(10), 'p1', c[1].str(10), '|pK-1|', up(c[-1]).str(5), 'rem', W.e.str(5), 'secs', round(time.time() - t, 2), flush=True)
        # compare with point evaluation from rig.py (different normalisation: factor (1 - i w km/kp))
        ctx.prec = 2000
        Wp = rig.wronskian(wc, l)[0]; fac = 1 - I * wc * rig.arb(fmpq(20580, 1552661)) / rig.arb(fmpq(9, 782))
        ctx.prec = 256
        print('   point check', (Wp * fac).str(10))
