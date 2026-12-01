"""r19 certificate C-II/III (Claude): bent RL paths, uniform in l >= 40 (h = L^{-1/2} in (0, h0], h0 = 1640^{-1/2}),
for an E-cell [E1, E2] (E = wR^2/L) and all gam in [0, alpha0].
Path: validated non-autonomous ray (rig_path2) with theta = pi/4 + delta(s), delta = dc (core |s|<=s0), smoothstep to d_out.
Multiplier g = sqrt(L) G(s), G = -kK*Om*lam * s (1 - (s/s1)^2)^2 on |s| < s1 (C^1), 0 outside.
On each sub-interval: A = cos2t (ReV0 - E) - sin2t ImV0 - G^2, B1 = -2 sqrt(E) gam sin2t - G', C = cos2t (ReV1 + gam^2) - sin2t ImV1 - t'^2/4.
Pass if (i) A + h0 min(0,B1) + h0^2 min(0,C) > 0, or (ii) A >= 0 and B1 + h0 min(0,C) > 0 (lower bounds).
dc = 0 core: theta = pi/4 exactly there, so cos2t = 0, sin2t = 1, t' = 0 are used exactly; near s = 0 the factorisation
A = -s^2 (c2 + c3 s + ...) - G^2 with c0 = c1 = 0 (exact: r_ph real critical point of V0) is used on |s| <= s_fac.
Horizon tails: disc lemma with theta = pi/4 + d_out: A >= sin2d (E - ReV0) - cos2d |ImV0| ... checked on the whole disc.
"""
import math, sys, json, time
from flint import acb, arb, acb_series, ctx
import rig_ray as RR
import rig_path2 as RP2


def LU(x):
    """explicit [lower, upper] string (arb's short display can hide the midpoint)."""
    return '[%.6g, %.6g]' % (float(x.lower()), float(x.upper()))

ctx.prec = 128


def ipow(x, n):
    """x**n by repeated multiplication (python-flint arb ** int is loose / nan for balls containing 0)."""
    out = x * 0 + 1
    for _ in range(n):
        out = out * x
    return out
KM = RR.KM
ALPHA0 = arb(3) / 5 * KM
import os
L0 = int(os.environ.get('R19_L0', '1640'))
H0 = 1 / arb(L0).sqrt()
RPH = (3 * RR.M + (9 * RR.M * RR.M - 8 * RR.Q2).sqrt()) / 2
OM2 = RR.f(acb(RPH)).real / RPH ** 2
OM = OM2.sqrt()
LAMB = 2 * (OM2 * (2 - 3 * RR.M / RPH)).sqrt() / (2 * RPH) * 2 / 2   # lambda = 2 gamma0 ; gamma0 = sqrt(mu(2-3M/r))/(2r)
LAMB = 2 * ((RR.f(acb(RPH)).real * (2 - 3 * RR.M / RPH)).sqrt() / (2 * RPH))


R0 = -(RR.RM + RR.RP + RR.RC)


def f_fact(r):
    """f in factored form (tight near the horizons): -(Lam/3)(r-rm)(r-rp)(r-rc)(r-r0)/r^2."""
    return -(RR.LAM / 3) * (r - RR.RM) * (r - RR.RP) * (r - RR.RC) * (r - R0) / (r * r)


def fp_fact(r):
    """f' from the product rule on the factored form."""
    P = (r - RR.RM) * (r - RR.RP) * (r - RR.RC) * (r - R0)
    dP = ((r - RR.RP) * (r - RR.RC) * (r - R0) + (r - RR.RM) * (r - RR.RC) * (r - R0)
          + (r - RR.RM) * (r - RR.RP) * (r - R0) + (r - RR.RM) * (r - RR.RP) * (r - RR.RC))
    return -(RR.LAM / 3) * (dP / (r * r) - 2 * P / (r * r * r))


def V0c(ball):
    c = acb(ball.mid()); rad = (ball - c).abs_upper()
    d = (RR.fp_c(ball) / (ball * ball) - 2 * RR.f(ball) / (ball * ball * ball)).abs_upper() * rad
    return RR.f(c) / (c * c) + acb(arb(0, d), arb(0, d))


def V1c(ball):
    c = acb(ball.mid()); rad = (ball - c).abs_upper()
    d = (RR.fp_c(ball) ** 2 / ball + RR.f(ball) * RR.fpp(ball) / ball - RR.f(ball) * RR.fp_c(ball) / (ball * ball)).abs_upper() * rad
    return RR.f(c) * RR.fp_c(c) / c + acb(arb(0, d), arb(0, d))


def Gfun(S, kK, s1):
    """G and G' on an interval S (G compactly supported in |s| < s1)."""
    K = kK * OM * LAMB
    if S.lower() >= s1 or S.upper() <= -s1:
        return arb(0), arb(0)
    z = S / s1
    G = -K * S * ipow(1 - z * z, 2)
    Gp = -K * (ipow(1 - z * z, 2) - 4 * z * z * (1 - z * z))
    # if S straddles +-s1 the formulas still enclose (polynomial continues), and outside it's 0: union
    if S.upper() > s1 or S.lower() < -s1:
        G = G.union(arb(0)); Gp = Gp.union(arb(0))
    return G, Gp


def criterion(A, B1, C):
    if not (A.is_finite() and B1.is_finite() and C.is_finite()):   # fail closed on NaN/inf (v2 after K2-P7 F1)
        return False, arb(-1)
    m1 = A + H0 * (B1 if B1.lower() < 0 else arb(0)) + H0 * H0 * (C if C.lower() < 0 else arb(0))
    if m1 > 0:
        return True, m1
    if A.lower() >= 0:
        m2 = B1 + H0 * (C if C.lower() < 0 else arb(0))
        if m2 > 0:
            return True, m2
    return False, m1


def cell(E1, E2, dc, d_out, s0, w, kK, s1, nsub=16, s_fac=None, verbose=False):
    pieces = RP2.bent_pieces(dc, d_out, s0, w)
    E = arb((E1 + E2) / 2, (E2 - E1) / 2 * 1.0000001) if isinstance(E1, float) else (E1 + E2) / 2 + arb(0, ((E2 - E1) / 2).upper())
    gam = arb(ALPHA0.mid() / 2, (ALPHA0 / 2).upper() * 1.0000001)       # [0, alpha0]
    s1a = arb(s1)
    worst = None; nfail = 0; where = None
    exact_core = (dc == 0.0)
    core_C = None
    tails = []
    for direction, hz, rad in ((-1, RR.RP, 0.01), (1, RR.RC, 0.02)):
        steps, fin = RP2.path_tube(pieces, direction, 4000, horizon_disc=(hz, rad))
        assert fin[3], "path did not reach the horizon disc"
        tails.append((hz, rad))
        for st in steps:
            for (S, R) in RP2.sub_eval(st, nsub):
                in_core = S.upper() <= s0 and S.lower() >= -s0
                if exact_core and in_core:
                    c2, s2, thp = arb(0), arb(1), arb(0)
                else:
                    th, thp = RP2.theta_eval(pieces, S)
                    c2, s2 = (2 * th).cos(), (2 * th).sin()
                v0 = V0c(R); v1 = V1c(R)
                G, Gp = Gfun(S, kK, s1a)
                A = c2 * (v0.real - E) - s2 * v0.imag - G * G
                B1 = -2 * E.sqrt() * gam * s2 - Gp
                C = c2 * (v1.real + gam * gam) - s2 * v1.imag - thp * thp / 4
                if exact_core and s_fac is not None and S.upper() <= s_fac and S.lower() >= -s_fac:
                    assert C.is_finite(), 'non-finite core C'   # v2 after K2-P7 F1
                    core_C = C if core_C is None or C.lower() < core_C.lower() else core_C
                    continue     # A handled by the factorisation lemma below; C tracked for B1 + h0 min(C,0) > 0
                ok, m = criterion(A, B1, C)
                if not ok:
                    nfail += 1
                    if where is None:
                        where = (S.str(5), R.str(5), A.str(4), B1.str(4), C.str(4))
                if worst is None or m.lower() < worst.lower():
                    worst = m
    # tails: whole disc, theta = pi/4 + d_out (constant), G = 0
    for (hz, rad) in tails:
        Dd = RR.disc(acb(hz), arb(rad))
        th = arb.pi() / 4 + arb(d_out)
        c2, s2 = (2 * th).cos(), (2 * th).sin()
        v0 = f_fact(Dd) / (Dd * Dd); v1 = f_fact(Dd) * fp_fact(Dd) / Dd
        A = c2 * (v0.real - E) - s2 * v0.imag
        B1 = -2 * E.sqrt() * gam * s2
        C = c2 * (v1.real + gam * gam) - s2 * v1.imag
        ok, m = criterion(A, B1, C)
        if not ok:
            nfail += 1; where = where or ("tail", str(hz), A.str(4), B1.str(4), C.str(4))
    res = dict(E=[str(E1), str(E2)], params=dict(dc=dc, d_out=d_out, s0=s0, w=w, kK=kK, s1=s1), nfail=nfail, worst=LU(worst), first_fail=where)
    if exact_core and s_fac is not None:
        fl = factor_lemma(kK, s1, s_fac, E, gam)
        # B/L >= s^2 Atilde + h B1 + h^2 C >= h (B1 + h0 min(C,0)) > 0 on the factorised core
        if fl["ok"] and core_C is not None:
            B1lo = fl["_B1"]
            ok2 = bool(B1lo + H0 * (core_C if core_C.lower() < 0 else arb(0)) > 0)
            fl["core_C"] = LU(core_C); fl["ok"] = ok2
        fl.pop("_B1", None)
        res["factorisation"] = fl
        if not fl["ok"]:
            res["nfail"] += 1
    return res


def factor_lemma(kK, s1, s_fac, E, gam, N=30):
    """|s| <= s_fac on the exact pi/4 core: A = -Im V0(r(s)) - G^2 = s^2 [ -(c2 + c3 s + ...) - K^2 (1-(s/s1)^2)^4 ],
    with r(s) the exact ray from r_ph (Taylor coefficients from the exact r_ph ball, Cauchy tail bound) and c0 = c1 = 0 exactly.
    Check A/s^2 > 0 and B1 = -2 sqrt(E) gam - G' > 0 (G' = -K(...) > 0 near 0), C bounded: then B >= L s^2 Ã + sqrt(L) B1 + C > 0."""
    e = acb(arb.pi() / 4).exp() if False else (acb(0, 1) * acb(arb.pi() / 4)).exp()
    c = acb(RPH)
    # Taylor of r(s) at s=0 (both signs of s: series in s)
    a = RR.taylor_coeffs(c, e, N)
    # Picard radius for the remainder: same as rig_ray.step
    rho = arb(0.05)
    D = RR.disc(c, rho)
    Mf = (RR.f(c).abs_upper() + RR.fp_c(D).abs_upper() * rho).upper()
    h = rho / Mf
    if not (arb(s_fac) < h * 0.5):
        return dict(ok=False, reason="s_fac too large for the Picard radius")
    q = arb(s_fac) / h
    # V0 composed with the series r(s): compute series of V0(r(s)) = f/r^2 to order N
    rs = acb_series(a, prec=N + 1)
    V0s = (1 - 2 * RR.M / rs + RR.Q2 / (rs * rs) - RR.LAM * rs * rs / 3) / (rs * rs)
    cs = V0s.coeffs()
    # remainder of V0(r(s)) beyond the computed terms: |V0| <= MV on D for |s|<=h (r stays in D) -> Cauchy |c_j| <= MV/h^j
    MV = (RR.f(D) / (D * D)).abs_upper()
    tailV = (MV * q ** (N + 1) / (1 - q)).upper()
    S = arb(0, float(s_fac) * 1.0000001)
    poly = acb(0)
    for j in range(len(cs) - 1, 1, -1):          # sum_{j>=2} c_j s^{j-2}
        poly = poly * acb(S) + cs[j]
    # Im part / s^2, with the remainder bound divided by s^2 >= ... -> use |rem| <= tailV/s^2 is unbounded; instead bound
    # the remainder in the form s^2 * MV/h^2 * q'^{N-1}/(1-q') with q' = s/h:
    rem_over_s2 = (MV / (h * h) * q ** (N - 1) / (1 - q)).upper()
    ImV0_over_s2 = poly.imag + arb(0, rem_over_s2)
    K = kK * OM * LAMB
    z2 = (S / arb(s1)) * (S / arb(s1))
    Atilde = -ImV0_over_s2 - K * K * ipow(1 - z2, 4)
    Gp = -K * (ipow(1 - z2, 2) - 4 * z2 * (1 - z2))
    B1 = -2 * E.sqrt() * gam - Gp
    ok = bool(Atilde.is_finite() and B1.is_finite() and Atilde > 0 and B1 > 0)
    return dict(ok=ok, Atilde=LU(Atilde), B1=LU(B1), c2=cs[2].str(6), _B1=B1)


if __name__ == "__main__":
    t0 = time.time()
    Om2 = float(OM2.mid())
    for (y1, y2, dc) in ((0.59, 0.61, -0.02), (0.995, 1.005, 0.0)):
        r = cell(y1 * y1 * Om2, y2 * y2 * Om2, dc, 0.3, 15.0, 15.0, 0.85, 14.9, s_fac=(0.6 if dc == 0.0 else None))
        print(r, f"{time.time()-t0:.1f}s", flush=True)
