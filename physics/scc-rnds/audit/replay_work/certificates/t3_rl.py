"""T3 float pre-checks P0, P1, P2, P3, P5 for lemma RL (complex r_* rays) on the r19 instance. (Claude, r19)
Absolute units r+ = 1.  Path: x = x_ph + s e^{i theta}, dr/ds = e^{i theta} f(r).
B(s) = cos2t (ReV - wR^2 + g^2_) - sin2t (ImV + 2 wR gam) - g^2 - g'   (theta' = 0 on rays).
"""
import sys, json, math
import numpy as np
from scipy.integrate import solve_ivp
from fractions import Fraction as F

rm, rp, rc = 0.95, 1.0, 2.0
Lam = 1200 / 4301; M = 6903 / 8602; Q2 = 3002 / 4301
km = 20580 / 1552661; kp = 9 / 782; kc = 147 / 2024
f = lambda r: 1 - 2 * M / r + Q2 / r ** 2 - Lam * r ** 2 / 3
fp = lambda r: 2 * M / r ** 2 - 2 * Q2 / r ** 3 - 2 * Lam * r / 3
rph = 1.433982755537753675550455775346642874884
Om = math.sqrt(f(rph)) / rph
lam = 2 * 2.536415478084476532435648695633205653761 * km
gam0 = 0.6 * km


def ray(theta, direction, smax=4000.0, tol=1e-3):
    """integrate from r_ph; direction=+1 forward (to rc), -1 backward (to r+). returns s array, r array."""
    e = np.exp(1j * theta) * direction

    def rhs(s, y):
        r = y[0] + 1j * y[1]
        d = e * f(r)
        return [d.real, d.imag]

    def hit(s, y):
        r = y[0] + 1j * y[1]
        return min(abs(r - rp), abs(r - rc)) - tol
    hit.terminal = True
    sol = solve_ivp(rhs, [0, smax], [rph, 0.0], rtol=1e-11, atol=1e-13, events=hit, dense_output=True, max_step=0.5)
    r = sol.y[0] + 1j * sol.y[1]
    return sol.t * direction, r, sol


def P0():
    out = {}
    for deg in [45, 50, 60, 67.5, 80]:
        th = math.radians(deg)
        sb, rb, _ = ray(th, -1)
        sf, rf, _ = ray(th, +1)
        allr = np.concatenate([rb, rf])
        res = dict(end_back=complex(rb[-1]), end_fwd=complex(rf[-1]),
                   to_rp=abs(rb[-1] - rp) <= 1.001e-3, to_rc=abs(rf[-1] - rc) <= 1.001e-3,
                   min_dist_rm=float(np.min(np.abs(allr - rm))), min_Re=float(np.min(allr.real)),
                   supV0=float(np.max(np.abs(f(allr) / allr ** 2))), supV1=float(np.max(np.abs(f(allr) * fp(allr) / allr))),
                   s_range=(float(sb[-1]), float(sf[-1])))
        res["pass"] = bool(res["to_rp"] and res["to_rc"] and res["min_dist_rm"] >= 0.005 and res["min_Re"] >= 0.9)
        out[deg] = res
        print("P0", deg, res, flush=True)
    return out


def P1():
    th = math.pi / 4
    sb, rb, _ = ray(th, -1); sf, rf, _ = ray(th, +1)
    s = np.concatenate([sb[::-1], sf[1:]]); r = np.concatenate([rb[::-1], rf[1:]])
    V0 = f(r) / r ** 2
    mask = np.abs(s) > 1e-9
    neg = -V0.imag[mask]
    ok = bool(np.all(neg > 0))
    ratio = -V0.imag[mask] / (Om ** 2 * lam ** 2 * s[mask] ** 2)
    # largest s1 such that ratio >= 0.5 for all |s| <= s1
    order = np.argsort(np.abs(s[mask]))
    s1 = 0.0
    for i in order:
        if ratio[i] >= 0.5:
            s1 = abs(s[mask][i])
        else:
            break
    print(f"P1: -ImV0>0 on whole 45deg ray: {ok} (min {neg.min():.3e}); ratio>=0.5 for |s|<= {s1:.2f} (1/lambda = {1/lam:.2f})", flush=True)
    return dict(pos=ok, minneg=float(neg.min()), s1=s1)


def Bfun(s, r, theta, ell, wR, gam, K, s1):
    L = ell * (ell + 1)
    V = f(r) * (L / r ** 2 + fp(r) / r)
    g = -K * s / (1 + (s / s1) ** 2)
    gp = -K * (1 - (s / s1) ** 2) / (1 + (s / s1) ** 2) ** 2
    c2, s2 = math.cos(2 * theta), math.sin(2 * theta)
    return c2 * (V.real - wR ** 2 + gam ** 2) - s2 * (V.imag + 2 * wR * gam) - g ** 2 - gp, g


def path(theta):
    sb, rb, _ = ray(theta, -1); sf, rf, _ = ray(theta, +1)
    return np.concatenate([sb[::-1], sf[1:]]), np.concatenate([rb[::-1], rf[1:]])


_cache = {}


def cpath(theta):
    key = round(theta, 12)
    if key not in _cache:
        _cache[key] = path(theta)
    return _cache[key]


def riccati_Q(theta, ell, wR, gam, K, s1, s_arr, r_arr):
    """Re m_L - g along the path (forward from left end) and Re m_R - g (backward from right end) at s=0."""
    L = ell * (ell + 1)
    w = wR - 1j * gam
    e2 = np.exp(2j * theta)
    sb, rb, solb = None, None, None
    # interpolate r(s) via dense outputs
    _, _, sol_b = ray(theta, -1); _, _, sol_f = ray(theta, +1)

    def r_of(s):
        if s <= 0:
            y = sol_b.sol(-s)
        else:
            y = sol_f.sol(s)
        return y[0] + 1j * y[1]

    def rhs(s, y):
        m = y[0] + 1j * y[1]
        r = r_of(s)
        V = f(r) * (L / r ** 2 + fp(r) / r)
        d = e2 * (V - w ** 2) - m * m
        return [d.real, d.imag]
    s_lo, s_hi = s_arr[0], s_arr[-1]
    mL0 = -1j * w * np.exp(1j * theta)
    mR0 = 1j * w * np.exp(1j * theta)
    solL = solve_ivp(rhs, [s_lo, 0.0], [mL0.real, mL0.imag], rtol=1e-9, atol=1e-12, dense_output=True, method="DOP853")
    solR = solve_ivp(rhs, [s_hi, 0.0], [mR0.real, mR0.imag], rtol=1e-9, atol=1e-12, dense_output=True, method="DOP853")
    gfun = lambda s: -K * s / (1 + (s / s1) ** 2)
    ssL = np.linspace(s_lo, 0, 400); ssR = np.linspace(s_hi, 0, 400)
    QL = solL.sol(ssL)[0] - gfun(ssL)
    QR = solR.sol(ssR)[0] - gfun(ssR)
    return float(QL.min()), float(QR.max())


def P2(ells=(20, 40, 80, 160, 2000, 10000), ys=(0.45, 0.6, 0.8, 0.95, 1, 1.05, 1.3, 2, 5), s1=None, do_ric=True):
    rows = []
    for ell in ells:
        L = ell * (ell + 1)
        k = Om * lam * math.sqrt(L)
        K = 0.7 * k
        for y in ys:
            wR = y * Om * math.sqrt(L)
            for gam in (gam0, 0.0):
                # recipe: delta = 1.5 arctan(gamma0/wR) (path fixed by gamma0, also used for gamma=0)
                delta = 1.5 * math.atan(gam0 / wR)
                theta = math.pi / 4 + delta
                s, r = cpath(theta)
                ss1 = s1 if s1 else 1.5 / lam
                B, g = Bfun(s, r, theta, ell, wR, gam, K, ss1)
                i = int(np.argmin(B))
                row = dict(ell=ell, y=y, gam=gam / km, minB_over_k=float(B[i] / k), at_s=float(s[i]),
                           at_r=complex(r[i]), endL=float(B[0] / k), endR=float(B[-1] / k))
                row["pass_B"] = row["minB_over_k"] >= 0.1
                if do_ric and gam > 0 and ell <= 160:
                    try:
                        qL, qR = riccati_Q(theta, ell, wR, gam, K, ss1, s, r)
                        row["QLmin"], row["QRmax"] = qL, qR
                        row["pass_Q"] = (qL > 0) and (qR < 0)
                    except Exception as ex:
                        row["ric_err"] = str(ex)
                rows.append(row)
                print("P2", {k_: (round(v, 4) if isinstance(v, float) else v) for k_, v in row.items() if k_ != "at_r"}, flush=True)
    return rows


def maxgamma(ell, y, s1fac=1.5):
    """P3: maximise over (K, delta) the largest gamma with min_s B > 0 (gamma used both in path end condition and B)."""
    L = ell * (ell + 1)
    k = Om * lam * math.sqrt(L)
    wR = y * Om * math.sqrt(L)
    best = (0, None)
    for Kf in [0.5, 0.7, 0.85, 0.95, 1.0]:
        for dfac in [1.2, 1.5, 2.0, 3.0]:
            lo, hi = 0.0, 1.2 * lam / 2
            for _ in range(22):
                gm = (lo + hi) / 2
                delta = dfac * math.atan(gm / wR)
                theta = math.pi / 4 + delta
                s, r = cpath(theta)
                B, _ = Bfun(s, r, theta, ell, wR, gm, Kf * k, s1fac / lam)
                ok = B.min() > 0 and wR * math.sin(theta) > gm * math.cos(theta)
                lo, hi = (gm, hi) if ok else (lo, gm)
            if lo > best[0]:
                best = (lo, (Kf, dfac))
    print(f"P3 l={ell} y={y}: gamma* = {best[0]/km:.4f} k-  (lambda/2 = {lam/2/km:.4f} k-) at (K/k, delta-factor)={best[1]}", flush=True)
    return best


def P5():
    th = 3 * math.pi / 8
    s, r = cpath(th)
    out = {}
    for ell in range(0, 41):
        L = ell * (ell + 1)
        V = f(r) * (L / r ** 2 + fp(r) / r)
        S = float(np.max(V.real + V.imag))
        R = gam0 + math.sqrt(2 * gam0 ** 2 + max(S, 0))
        out[ell] = R / km
    worst = max(out[l] / (40 * (l + 1)) for l in out)
    print("P5 R_l/k- :", {l: round(v, 1) for l, v in out.items() if l in (0, 1, 2, 5, 10, 20, 40)}, " max R_l/(40(l+1)k-) =", round(worst, 3), flush=True)
    return out, worst


if __name__ == "__main__":
    what = sys.argv[1:] or ["P0", "P1", "P5", "P3", "P2"]
    res = {}
    if "P0" in what: res["P0"] = P0()
    if "P1" in what: res["P1"] = P1()
    if "P5" in what: res["P5"] = P5()
    if "P3" in what: res["P3"] = maxgamma(20, 1.0)
    if "P2" in what: res["P2"] = P2()
    json.dump(res, open("t3_results.json", "w"), default=str, indent=1)
