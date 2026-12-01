"""Audit-own rigorous (Arb) evaluation of the radial Wronskian W_l(w), omega = kappa_- * w.
ODE (derive.py, verified symbolically), R = (r-1)^(-i om/2k+) (2-r)^(-i om/2kc) y:
   A y'' + (B0 - 2 i w B1) y' + (w^2 C2 - i w C1 - L C0) y = 0,
   A = Delta*qt, B0 = Delta'*qt, B1 = T1*qt, C2 = U, C1 = T1'*qt, C0 = qt.
yL: Frobenius exponent-0 solution at r=1 (yL(1)=1); yR: same at r=2. W = yL yR' - yL' yR at r = RM.
All series tails bounded by the geometric-majorant induction described in AUDIT.md.
Jets (value, d/dw) are carried so that for a ball w the output encloses W(w) and W'(w) for every w in the ball.
"""
import json, os
from fractions import Fraction as Fr
from flint import arb, acb, fmpq, fmpq_poly, ctx
ctx.prec = int(os.environ.get('AUD_PREC', '192'))
HERE = os.path.dirname(os.path.abspath(__file__))
_P = json.load(open(os.path.join(HERE, 'polys.json')))
def _poly(name):
    return fmpq_poly([fmpq(Fr(s).numerator, Fr(s).denominator) for s in _P[name]])
Delta, T1, U, qt = _poly('Delta'), _poly('T1'), _poly('U'), _poly('qt')
PA = Delta * qt; PB0 = Delta.derivative() * qt; PB1 = T1 * qt; PC2 = U; PC1 = T1.derivative() * qt; PC0 = qt
RM = Fr(29, 20)
I = acb(0, 1)

def _shift(p, r0, n):
    q = p(fmpq_poly([fmpq(r0.numerator, r0.denominator), 1]))
    c = [arb(q[i]) for i in range(n)]
    return c

def _fl(x):  # float of fmpq-coefficient arb midpoint
    return float(x.mid())

class Station:
    def __init__(self, r0, kind):
        self.r0, self.kind = r0, kind
        self.A = _shift(PA, r0, 7); self.B0 = _shift(PB0, r0, 6); self.B1 = _shift(PB1, r0, 6)
        self.C2 = _shift(PC2, r0, 5); self.C1 = _shift(PC1, r0, 5); self.C0 = _shift(PC0, r0, 5)
        if kind == 'frob':
            assert self.A[0] == 0
            self.Ah = self.A[1:]          # A = x*Ah
            lead = self.Ah
        else:
            lead = self.A
        # rho: sum_{j>=1} |lead_j/lead_0| rho^j = 1/2  (float bisection, then rounded DOWN to a dyadic rational)
        a = [abs(_fl(c) / _fl(lead[0])) for c in lead]
        lo, hi = 0.0, 10.0
        for _ in range(200):
            m = 0.5 * (lo + hi)
            if sum(a[j] * m ** j for j in range(1, len(a))) < 0.5: lo = m
            else: hi = m
        self.rho = Fr(int(lo * 2 ** 40), 2 ** 40)
        rho = arb(fmpq(self.rho.numerator, self.rho.denominator))
        self.rho_arb = rho
        self.SA = sum((abs(lead[j] / lead[0]) * rho ** j for j in range(1, len(lead))), arb(0))
        assert self.SA < 0.51
        self.lead0 = abs(lead[0])

def build_path(start, direction, theta=Fr(9, 10)):
    """stations from horizon 'start' (1 or 2) towards RM; returns list of (station, step x) """
    out = []
    st = Station(Fr(start), 'frob')
    r = Fr(start)
    while True:
        x = st.rho * theta
        x = Fr(int(x * 2 ** 20), 2 ** 20) * direction
        nr = r + x
        if (direction > 0 and nr >= RM) or (direction < 0 and nr <= RM):
            out.append((st, RM - r)); break
        out.append((st, x)); r = nr; st = Station(r, 'ord')
    return out

PATH_L = build_path(1, +1)
PATH_R = build_path(2, -1)

def _up(x):
    return x.abs_upper()

def _jn(v, d):
    return _up(v) + _up(d)

def _coefs(st, w, L):
    Bv = [st.B0[j] - 2 * I * w * st.B1[j] for j in range(6)]
    Bd = [-2 * I * st.B1[j] for j in range(6)]
    w2 = w * w
    Cv = [w2 * st.C2[j] - I * w * st.C1[j] - L * st.C0[j] for j in range(5)]
    Cd = [2 * w * st.C2[j] - I * st.C1[j] for j in range(5)]
    return Bv, Bd, Cv, Cd

def _ball(t):
    t = arb(t).upper() if not isinstance(t, arb) else t.upper()
    z = arb(0, t)
    return acb(z, z)

def _finish(cv, cd, N, M, st, x, tol):
    """evaluate sum_{k<=N} c_k x^k and derivative with rigorous tails; M: ||c_k|| <= M rho^-k for k>N."""
    xa = arb(fmpq(x.numerator, x.denominator))
    th = abs(xa) / st.rho_arb
    assert th < 1
    tv = M * th ** (N + 1) / (1 - th)
    td = M / abs(xa) * th ** (N + 1) * ((N + 1) / (1 - th) + th / (1 - th) ** 2)
    yv = acb(0); yd = acb(0); pv = acb(0); pd = acb(0)
    for k in range(N, -1, -1):
        yv = yv * xa + cv[k]; yd = yd * xa + cd[k]
    for k in range(N, 0, -1):
        pv = pv * xa + k * cv[k]; pd = pd * xa + k * cd[k]
    bt, bd = _ball(tv), _ball(td)
    return (yv + bt, yd + bt), (pv + bd, pd + bd), float(tv.upper()), float(td.upper())

def taylor_step(st, x, y, yp, w, L, Nmin=40, tol=None):
    A = st.A; A0 = A[0]; rho = st.rho_arb
    Bv, Bd, Cv, Cd = _coefs(st, w, L)
    SB = sum((_jn(Bv[j], Bd[j]) * rho ** (j + 1) for j in range(6)), arb(0)) / st.lead0
    SC = sum((_jn(Cv[j], Cd[j]) * rho ** (j + 2) for j in range(5)), arb(0)) / st.lead0
    # smallest N with q*(N-1) = SA + SB/(N+1) + SC/((N+1)N) <= 1
    N = Nmin
    while not (st.SA + SB / (N + 1) + SC / ((N + 1) * N) < 1):
        N += 8
        if N > 20000: raise RuntimeError('N too large')
    cv = [y[0], yp[0]]; cd = [y[1], yp[1]]
    def extend(upto):
        for n in range(len(cv) - 2, upto - 1):
            sv = acb(0); sd = acb(0)
            for m in range(0, 6):
                k = n + 1 - m
                if k < 0: break
                gv = Bv[m] * (n + 1 - m); gd = Bd[m] * (n + 1 - m)
                if m + 1 <= 6: gv = gv + A[m + 1] * ((n + 1 - m) * (n - m))
                if m >= 1: gv = gv + Cv[m - 1]; gd = gd + Cd[m - 1]
                sv += gv * cv[k]; sd += gv * cd[k] + gd * cv[k]
            den = A0 * ((n + 2) * (n + 1))
            cv.append(-sv / den); cd.append(-sd / den)
    while True:
        extend(N)
        M = arb(0)
        for k in range(N - 5, N + 1):
            M = M.max(_jn(cv[k], cd[k]) * rho ** k)
        M = M.upper()
        res = _finish(cv, cd, N, M, st, x, tol)
        scale = float((_jn(*res[0]) + _jn(*res[1])).upper())
        if res[2] + res[3] <= (tol or 2.0 ** (-ctx.prec + 40)) * max(scale, 1e-300) or N > 6000:
            return res[0], res[1], N
        N += 16

def frob_step(st, x, w, L, Nmin=30, tol=None):
    Ah = st.Ah; A0 = Ah[0]; rho = st.rho_arb
    Bv, Bd, Cv, Cd = _coefs(st, w, L)
    e2 = Bv[0] / A0 - 1                    # 2e (value), n + 2e = divisor / (A0 n)
    g = (-e2.real).upper(); g = g.max(arb(0)) if hasattr(g, 'max') else g
    e1 = _up(Bd[0] / A0)
    SB = sum((_jn(Bv[j], Bd[j]) * rho ** j for j in range(1, 6)), arb(0)) / st.lead0
    SC = sum((_jn(Cv[j - 1], Cd[j - 1]) * rho ** j for j in range(1, 6)), arb(0)) / st.lead0
    def qstar(n):
        if not (n > g): return arb(2)
        F = n / (n - g) + e1 * n / (n - g) ** 2
        return F * (st.SA + SB / n + SC / (n * n))
    N = Nmin
    while not (qstar(N + 1) < 1):
        N += 8
        if N > 20000: raise RuntimeError('N too large')
    cv = [acb(1)]; cd = [acb(0)]
    def extend(upto):
        for n in range(len(cv), upto + 1):
            sv = acb(0); sd = acb(0)
            for j in range(1, 6):
                k = n - j
                if k < 0: break
                hv = Ah[j] * ((n - j) * (n - j - 1)) + Bv[j] * (n - j) + Cv[j - 1]
                hd = Bd[j] * (n - j) + Cd[j - 1]
                sv += hv * cv[k]; sd += hv * cd[k] + hd * cv[k]
            Dv = A0 * (n * (n - 1)) + Bv[0] * n; Dd = Bd[0] * n
            v = -sv / Dv
            cv.append(v); cd.append((-sd - Dd * v) / Dv)
    while True:
        extend(N)
        M = arb(0)
        for k in range(max(N - 4, 0), N + 1):
            M = M.max(_jn(cv[k], cd[k]) * rho ** k)
        M = M.upper()
        res = _finish(cv, cd, N, M, st, x, tol)
        scale = float((_jn(*res[0]) + _jn(*res[1])).upper())
        if res[2] + res[3] <= (tol or 2.0 ** (-ctx.prec + 40)) * max(scale, 1e-300) or N > 6000:
            return res[0], res[1], N
        N += 16

def solve(path, w, L, info=None):
    st, x = path[0]
    y, yp, N = frob_step(st, x, w, L)
    if info is not None: info.append(N)
    for st, x in path[1:]:
        y, yp, N = taylor_step(st, x, y, yp, w, L)
        if info is not None: info.append(N)
    return y, yp

def wronskian(w, l, info=None):
    """w: acb (point or ball). Returns (W, dW/dw) enclosures valid for all points of the ball."""
    L = l * (l + 1)
    w = acb(w)
    yl, ylp = solve(PATH_L, w, L, info)
    yr, yrp = solve(PATH_R, w, L, info)
    Wv = yl[0] * yrp[0] - ylp[0] * yr[0]
    Wd = yl[1] * yrp[0] + yl[0] * yrp[1] - ylp[1] * yr[0] - ylp[0] * yr[1]
    return Wv, Wd

if __name__ == '__main__':
    import time
    print('left stations', [(str(s.r0), float(x)) for s, x in PATH_L])
    print('right stations', [(str(s.r0), float(x)) for s, x in PATH_R])
    for (w, l) in [(acb(0), 0), (acb(1, -0.3), 0), (acb('12.476781', '-2.565988'), 1), (acb(50, -0.6), 3), (acb(100, -0.6), 9)]:
        info = []; t = time.time(); W, Wd = wronskian(w, l, info); print(l, w, W.str(15), Wd.str(15), 'N', info, round(time.time() - t, 3))
    # derivative sanity: finite difference
    h = acb('1e-12'); a = wronskian(acb(3, -0.2), 2); b = wronskian(acb(3, -0.2) + h, 2)
    print('fd', ((b[0] - a[0]) / h).str(12), a[1].str(12))
    for rad in ('0.001', '0.01', '0.05'):
        w = acb(arb(5, rad), arb('-0.3', rad)); W, Wd = wronskian(w, 2); print('ball rad', rad, W.str(8), Wd.str(8))
