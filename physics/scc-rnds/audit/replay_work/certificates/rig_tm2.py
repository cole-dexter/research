"""[fast acb_poly version of rig_tm.py] Rigorous Wronskian enclosure on a w-disc via Taylor models in delta = w - w_c (Claude, r19 gate T2). PROTOTYPE.

A Taylor model T = (p, e): for every |delta| <= eps,  f(delta) in p(delta) + D(0, e),  deg p < K.
Everything (series recurrences, tails, transfer matrices, horizon prefactor P^2) is carried as TMs, so the
dependency problem of plain w-balls is pushed into degree-K remainders of size ~ (eps * growth)^K.
Exact rational instance data come from rig_wronski.Instance.
"""
from fractions import Fraction as F
from flint import acb, arb, ctx
import time, math
from rig_wronski import Instance, shift_exact, frac_arb, find_rho, up

ctx.prec = 256


from flint import acb_poly


class TM:
    """Taylor model on acb_poly (C-level coefficient arithmetic). f(delta) in p(delta) + D(0,e) for |delta|<=eps, deg p < K."""
    __slots__ = ("p", "e")
    K = 16
    eps = arb(0)

    def __init__(self, p, e=None):
        if not isinstance(p, acb_poly):
            p = acb_poly(list(p))
        e = arb(0) if e is None else e
        if p.length() > TM.K:
            hi = p.right_shift(TM.K)
            e = e + TM.pnorm(hi.coeffs(), TM.K)
            p = p.truncate(TM.K)
        self.p = p
        self.e = e

    @staticmethod
    def pnorm(coeffs, start=0):
        s = arb(0)
        ep = TM.eps
        pw = ep ** start
        for c in coeffs:
            s += c.abs_upper() * pw
            pw *= ep
        return s.upper()

    def coef(self, k):
        c = self.p.coeffs()
        return c[k] if k < len(c) else acb(0)

    def norm(self):
        return (TM.pnorm(self.p.coeffs()) + self.e).upper()

    @staticmethod
    def const(c):
        return TM(acb_poly([c]))

    def __add__(self, o):
        if not isinstance(o, TM):
            o = TM.const(o)
        return TM(self.p + o.p, self.e + o.e)

    __radd__ = __add__

    def __neg__(self):
        return TM(-self.p, self.e)

    def __sub__(self, o):
        return self + (-o)

    def scale(self, c):
        return TM(self.p * c, self.e * c.abs_upper())

    def mul_poly(self, q):
        qp = acb_poly(list(q))
        return TM(self.p * qp, self.e * TM.pnorm(q))

    def __mul__(self, o):
        if not isinstance(o, TM):
            return self.scale(o if isinstance(o, acb) else acb(o))
        e = self.e * TM.pnorm(o.p.coeffs()) + o.e * TM.pnorm(self.p.coeffs()) + self.e * o.e
        return TM(self.p * o.p, e)

    def inv(self):
        K = TM.K
        f = self.p.coeffs() + [acb(0)] * K
        s = [acb(0)] * K
        s[0] = 1 / f[0]
        for n in range(1, K):
            acc = acb(0)
            for k in range(1, n + 1):
                acc += f[k] * s[n - k]
            s[n] = -acc * s[0]
        S = TM(acb_poly(s))
        r = (self * S) - TM.const(acb(1))
        rn = r.norm()
        assert rn < 1, "TM inverse: remainder too large"
        e = (TM.pnorm(s) * rn / (1 - rn)).upper()
        return TM(acb_poly(s), e)

    def sup_lower_at0(self):
        c = self.p.coeffs()
        return c[0].abs_lower() - TM.pnorm(c[1:], 1) - self.e


def tm_exp_linear(c0, c1):
    """exp(c0 + c1*delta) as TM."""
    K = TM.K
    E0 = c0.exp()
    p = []
    term = acb(1)
    for k in range(K):
        p.append(E0 * term)
        term = term * c1 / (k + 1)
    x = (c1.abs_upper() * TM.eps)
    rem = (E0.abs_upper() * x ** K / math.factorial(K) * x.exp()).upper()
    return TM(p, rem)


def coeffs_tm(inst, ell, wc, x0):
    """a: acb list (w-free); b: list of [b0,b1] (b = b0 + b1 delta); c: list of [c0,c1,c2]."""
    A, B0, B1, C0, C1, C2 = inst.eq_polys(ell)
    I = acb(0, 1)
    sa = [acb(frac_arb(v)) for v in shift_exact(A, x0)]
    sB0, sB1 = shift_exact(B0, x0), shift_exact(B1, x0)
    nb = max(len(sB0), len(sB1)); sB0 += [F(0)] * (nb - len(sB0)); sB1 += [F(0)] * (nb - len(sB1))
    sb = []
    for u, v in zip(sB0, sB1):
        U, V = acb(frac_arb(u)), I * acb(frac_arb(v))
        sb.append([U + wc * V, V])
    sC0, sC1, sC2 = shift_exact(C0, x0), shift_exact(C1, x0), shift_exact(C2, x0)
    nc = max(len(sC0), len(sC1), len(sC2))
    sC0 += [F(0)] * (nc - len(sC0)); sC1 += [F(0)] * (nc - len(sC1)); sC2 += [F(0)] * (nc - len(sC2))
    sc = []
    for u, v, t in zip(sC0, sC1, sC2):
        U, V, T = acb(frac_arb(u)), I * acb(frac_arb(v)), acb(frac_arb(t))
        sc.append([U + wc * V + wc * wc * T, V + 2 * wc * T, T])
    return sa, sb, sc


def unif(poly):
    """uniform bound of |poly(delta)| over the disc."""
    return TM.pnorm(poly)


def series_ordinary_tm(a, b, c, y0, dy0, nmax):
    co = [y0, dy0]
    inva0 = 1 / a[0]
    for n in range(0, nmax - 1):
        s = TM.const(acb(0))
        for k in range(1, len(a)):
            j = n - k + 2
            if j >= 0:
                s = s + co[j].scale(a[k] * (j * (j - 1)))
        for k in range(len(b)):
            j = n - k + 1
            if j >= 1:
                s = s + co[j].mul_poly([b[k][0] * j, b[k][1] * j])
        for k in range(len(c)):
            j = n - k
            if j >= 0:
                s = s + co[j].mul_poly(c[k])
        co.append(s.scale(-inva0 / ((n + 2) * (n + 1))))
    N = nmax - 1
    a0l = a[0].abs_lower()
    M = max(len(a) - 1, len(b), len(c) + 1)
    betas = []
    for m in range(1, M + 1):
        am = a[m].abs_upper() if m < len(a) else arb(0)
        bm = unif(b[m - 1]) if m - 1 < len(b) else arb(0)
        cm = unif(c[m - 2]) if 0 <= m - 2 < len(c) else arb(0)
        betas.append(((am + bm / (N + 1) + cm / ((N + 1) * (N + 2))) / a0l).upper())
    return co, betas


def series_singular_tm(a, b, c, nmax):
    co = [TM.const(acb(1))]
    for n in range(0, nmax):
        s = TM.const(acb(0))
        for k in range(1, len(a)):
            j = n - k + 2
            if 0 <= j <= n:
                s = s + co[j].scale(a[k] * (j * (j - 1)))
        for k in range(1, len(b)):
            j = n - k + 1
            if 1 <= j <= n:
                s = s + co[j].mul_poly([b[k][0] * j, b[k][1] * j])
        for k in range(len(c)):
            j = n - k
            if 0 <= j <= n:
                s = s + co[j].mul_poly(c[k])
        den = TM([a[1] * n + b[0][0], b[0][1]]).scale(acb(n + 1))
        co.append((-s) * den.inv())
    N = nmax
    a1 = a[1].abs_lower(); b0 = unif(b[0])
    D = arb(N) * a1 - b0
    assert D > 0, "singular majorant: nmax too small for |w|"
    M = max(len(a) - 1, len(b), len(c) + 1)
    betas = []
    for m in range(1, M + 1):
        am = a[m + 1].abs_upper() if m + 1 < len(a) else arb(0)
        bm = unif(b[m]) if m < len(b) else arb(0)
        cm = unif(c[m - 1]) if m - 1 < len(c) else arb(0)
        betas.append(((am * N + bm + cm / (N + 1)) / D).upper())
    return co, betas


def ev_tm(co, betas, h, rho=None):
    """Sum co_k h^k and derivative, plus majorant tails (uniform over the disc)."""
    y = TM.const(acb(0)); dy = TM.const(acb(0))
    hb = acb(frac_arb(h))
    for k in range(len(co) - 1, -1, -1):
        y = y.scale(hb) + co[k]
    for k in range(len(co) - 1, 0, -1):
        dy = dy.scale(hb) + co[k].scale(acb(k))
    habs = abs(frac_arb(h))
    if rho is None:
        rho = find_rho(betas, float(habs.mid()) * 1.0001, 50.0)
    if rho is None or not (habs < rho):
        raise RuntimeError("majorant failed")
    n = len(co)
    Kb = arb(0)
    for j in range(n):
        v = (co[j].norm() * rho ** j).upper()
        if v > Kb:
            Kb = v
    q = habs / rho
    t0 = (Kb * q ** n / (1 - q)).upper()
    t1 = ((Kb / habs) * q ** n * (n - (n - 1) * q) / (1 - q) ** 2).upper()
    y.e = y.e + t0
    dy.e = dy.e + t1
    return y, dy


def march_tm(inst, ell, wc, r, y, dy, r_end, frac, nmax):
    nsteps = 0
    while r != r_end:
        a, b, c = coeffs_tm(inst, ell, wc, r)
        one, zero = TM.const(acb(1)), TM.const(acb(0))
        co1, be1 = series_ordinary_tm(a, b, c, one, zero, nmax)
        rho = find_rho(be1, 1e-12, 50.0)
        hmax = F(int(float(rho.mid()) * float(frac) * 2 ** 20), 2 ** 20)
        h = min(hmax, abs(r_end - r)) * (1 if r_end > r else -1)
        co2, be2 = series_ordinary_tm(a, b, c, zero, one, nmax)
        u1, du1 = ev_tm(co1, be1, h, rho)
        u2, du2 = ev_tm(co2, be2, h, rho)
        y, dy = u1 * y + u2 * dy, du1 * y + du2 * dy
        r = r + h
        nsteps += 1
    return y, dy, nsteps


def W_tm(inst, ell, wc, eps, rmatch=F(3, 2), x0L=F(1, 100), x0R=F(1, 10), frac=F(3, 5), nmax=None, K=16):
    """TM of Wc(delta) = Delta P^2 W_y at rmatch, for |delta| <= eps."""
    TM.K = K
    TM.eps = arb(eps.mid()) + eps.rad() if isinstance(eps, arb) else arb(eps)
    if nmax is None:
        nmax = int(2.2 * float(wc.abs_upper().mid()) / float(inst.kp) + 80)
    a, b, c = coeffs_tm(inst, ell, wc, inst.rp)
    co, be = series_singular_tm(a, b, c, nmax)
    rL = find_rho(be, 1e-12, 50.0)
    x0L = min(x0L, F(int(float(rL.mid()) * 0.6 * 2 ** 24), 2 ** 24))
    yL, dyL = ev_tm(co, be, x0L)
    yL, dyL, nL = march_tm(inst, ell, wc, inst.rp + x0L, yL, dyL, rmatch, frac, max(nmax, 120))
    a, b, c = coeffs_tm(inst, ell, wc, inst.rc)
    co, be = series_singular_tm(a, b, c, max(nmax, 120))
    rR = find_rho(be, 1e-12, 50.0)
    x0R = min(x0R, F(int(float(rR.mid()) * 0.6 * 2 ** 24), 2 ** 24))
    yR, dyR = ev_tm(co, be, -x0R)
    yR, dyR, nR = march_tm(inst, ell, wc, inst.rc - x0R, yR, dyR, rmatch, frac, max(nmax, 120))
    Wy = yL * dyR - dyL * yR
    I = acb(0, 1)
    L1 = acb(frac_arb(rmatch - inst.rp).log()); L2 = acb(frac_arb(inst.rc - rmatch).log())
    ga = -I / frac_arb(inst.kp)   # 2a = -i w / k+
    gb = -I / frac_arb(inst.kc)
    P2 = tm_exp_linear((ga * L1 + gb * L2) * wc, ga * L1 + gb * L2)
    De = acb(frac_arb(sum(cf * rmatch ** (len(inst.Delta) - 1 - i) for i, cf in enumerate(inst.Delta))))
    return (Wy * P2).scale(De), nL + nR


if __name__ == "__main__":
    inst = Instance(F(19, 20), 1, 2)
    km = frac_arb(inst.km)
    for ell, s, epsk in [(0, (0, -0.6), 0.05), (0, (18.95, -0.6), 0.05), (1, (12.4767813936, -2.56598763115), 0.0)]:
        wc = acb(arb(s[0]), arb(s[1])) * km
        t = time.time()
        W, ns = W_tm(inst, ell, wc, arb(epsk * 1.4143) * km)
        lb = W.sup_lower_at0()
        print(f"l={ell} s={s} eps={epsk}k-: W0={W.coef(0).str(8)} rem={float(W.e.mid()):.2e} lower|W|>={float(lb.mid()):.3e} steps={ns} {time.time()-t:.1f}s", flush=True)


def tm_exp_quadratic(c1, c2):
    """exp(c1*delta + c2*delta^2) as TM = exp(c1 delta) * exp(c2 delta^2); the second factor's series
    sum_k (c2 delta^2)^k/k! is truncated at degree < K with remainder <= x^m/m! e^x, x = |c2| eps^2, m = ceil(K/2)."""
    K = TM.K
    E1 = tm_exp_linear(acb(0), c1)
    m = (K + 1) // 2
    p = [acb(0)] * K
    term = acb(1)
    for k in range(m):
        if 2 * k < K:
            p[2 * k] = term
        term = term * c2 / (k + 1)
    x = (c2.abs_upper() * TM.eps * TM.eps)
    rem = (x ** m / math.factorial(m) * x.exp()).upper()
    return E1 * TM(p, rem)
