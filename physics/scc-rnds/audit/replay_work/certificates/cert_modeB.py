"""r19 certificate C-V (Claude): mode B (small wR, real axis), uniform in l >= 40, as half-certificates meeting at r_ph with g = 0.
LEFT. sigma := 2k+/(L + 2k+) in [0, sigma_max] (r+ = 1), r - r+ = sigma z.  y_L = sum c_n (r-r+)^n, d_n := c_n sigma^n:
  d_{n+1} (n+1)(a1 n + b0) = - sum_{k>=1} [ a_{k+1} sigma^k (n+1-k)(n-k) + b_k sigma^k (n+1-k) + ct_{k-1} ] d_{n+1-k},
  ct_{k-1} = sigma^k c_{k-1} = -2k+ (1 - sigma) sigma^{k-1} Pd_{k-1} + sigma^k (w (iC1)_{k-1} + w^2 q_{k-1})   (L = 2k+/sigma - 2k+).
  sigma = 0 gives the Bessel series d_{n+1} = d_n/((n+1)(n+1+nu)), nu = -i w/k+.
  m_L(z_a) = Fq(r_a) [ A + z_a y_z/y + sigma z_a / r_a - sigma z_a Bc/(rc - r_a) ],  A = -i w/(2k+), Bc = -i w/(2kc).
  Need Q_L(x_a) = Re m_L - g(x_a) > 0, g(x_a) = -(gam + eta).
  Real axis [x_a, x_m]: B = V - wR^2 + gam^2 - g^2 - g_x > 0, V = 2k+ (1-sigma) z Fq/r^2 + sigma z Fq f'/r in the layer z in [z_a, z_b];
  g = -(gam+eta) phi((x - x_a)/Xg), phi(t) = 1 - 3t^2 + 2t^3 on [0,1], 0 after (C^1); x - x_a in [ln(z/z_a)/Fq_max, ln(z/z_a)/Fq_min].
  Ramp must end inside the layer; outer part (z >= z_b, g = 0): B >= L V0(r_b) - sup|V1| - wR^2 (V0 increasing on (r+, r_ph), exact).
RIGHT: mirror with sigma_R := 2kc/(L/rc^2 - 2kc/rc), rc - r = sigma_R z, Q_R(x_b) = Re m_R - g(x_b) < 0 with g(x_b) = +(gam+eta).
"""
import math, sys, json
from fractions import Fraction as Fr
from flint import acb, arb, ctx
import rig_ray as RR
import cert_bent as CB
import cert_layer as CL
from rig_wronski import Instance, shift_exact, frac_arb

ctx.prec = 128
INST = Instance(Fr(19, 20), 1, 2)
KP, KC = RR.KP, RR.KC
SV1 = arb("0.0011888")      # rigorous sup |V1| on [r+, rc] from cert_layer.sup_V1 (<= 0.00118873 + 3.7e-9)


def coeff_lists(side, ell):
    """exact shifted coefficient lists at the horizon: a_j, (B0_j, B1_j), Pd_j, (C1_j, C2_j) with C = -L Pd + w*i*C1 + w^2*C2."""
    A, B0, B1, C0, C1, C2 = INST.eq_polys(ell)
    x0 = INST.rp if side == "L" else INST.rc
    sa = shift_exact(A, x0); sB0 = shift_exact(B0, x0); sB1 = shift_exact(B1, x0)
    sPd = shift_exact(INST.Pd, x0); sC1 = shift_exact(C1, x0); sC2 = shift_exact(C2, x0)
    ar = lambda L: [frac_arb(v) for v in L]
    return ar(sa), ar(sB0), ar(sB1), ar(sPd), ar(sC1), ar(sC2)


def series_scaled(side, w, sig, N=45):
    """d_0..d_N (acb) for y in the scaled variable, plus a geometric majorant tail bound valid for every sig in the ball."""
    a, B0, B1, Pd, C1, C2 = coeff_lists(side, 0)
    I = acb(0, 1)
    s = acb(sig) if side == "L" else -acb(sig)          # x = r - r_h = s z  (right: r - rc = -sigma_R z)
    kap = KP if side == "L" else KC
    # L-coefficient: -L Pd; left L = 2k+/sigma - 2k+ ; right L = rc^2 (2kc/sigma + 2kc/rc)
    def ct(k):  # sigma-scaled C coefficient c~_{k-1} = s^k c_{k-1}
        j = k - 1
        pd = Pd[j] if j < len(Pd) else arb(0)
        c1 = C1[j] if j < len(C1) else arb(0)
        c2 = C2[j] if j < len(C2) else arb(0)
        if side == "L":
            Lpart = -(2 * KP) * (1 - sig) * acb(pd) * s ** (k - 1)      # -L s^k Pd_j with L s = 2k+(1 - sigma)
        else:
            Lpart = -(RR.RC * RR.RC) * (2 * KC + 2 * KC * sig / RR.RC) * acb(pd) * (-1) * s ** (k - 1)   # -L s^k Pd_j, L s = -rc^2(2kc + 2kc sig/rc)
        return Lpart + s ** k * (w * I * acb(c1) + w * w * acb(c2))
    b = [acb(B0[j]) + w * I * acb(B1[j]) if j < len(B1) else acb(B0[j]) for j in range(len(B0))]
    d = [acb(1)]
    for n in range(N):
        acc = acb(0)
        for k in range(1, n + 2):
            ak = acb(a[k + 1]) if k + 1 < len(a) else acb(0)
            bk = b[k] if k < len(b) else acb(0)
            term = ak * s ** k * ((n + 1 - k) * (n - k)) + bk * s ** k * (n + 1 - k) + ct(k)
            acc += term * d[n + 1 - k]
        d.append(-acc / ((n + 1) * (acb(a[1]) * n + b[0])))
    # majorant: for n >= N, |d_{n+1}| <= sum_m beta_m |d_{n+1-m}|
    smax = arb(sig.upper())
    a1 = acb(a[1]).abs_lower(); b0 = b[0].abs_upper()
    D = arb(N) * a1 - b0
    assert D > 0
    M = max(len(a), len(b), 8) + 2
    betas = []
    for m in range(1, M):
        am = (acb(a[m + 1]).abs_upper() if m + 1 < len(a) else arb(0)) * smax ** m
        bm = (b[m].abs_upper() if m < len(b) else arb(0)) * smax ** m
        cm = ct(m).abs_upper()
        betas.append(((am * N + bm + cm / (N + 1)) / D).upper())
    return d, betas


def eval_y(d, betas, z):
    y = acb(0); dy = acb(0)
    for k in range(len(d) - 1, -1, -1):
        y = y * z + d[k]
    for k in range(len(d) - 1, 0, -1):
        dy = dy * z + k * d[k]
    zabs = acb(z).abs_upper()
    from rig_wronski import find_rho
    rho = find_rho(betas, float(zabs.mid()) * 1.0001, 1e6)
    assert rho is not None and zabs < rho, "majorant radius too small"
    n = len(d)
    K = arb(0)                         # rigorous max of the upper bounds (v2 after red team F1: v1 compared ball midpoints)
    for j in range(n):
        v = (d[j].abs_upper() * rho ** j).upper()
        if v > K:
            K = v
    q = zabs / rho
    t0 = (K * q ** n / (1 - q)).upper(); t1 = ((K / zabs) * q ** n * (n - (n - 1) * q) / (1 - q) ** 2).upper()
    return y + acb(arb(0, t0), arb(0, t0)), dy + acb(arb(0, t1), arb(0, t1))


def half_B(side, w1, w2, za, eta, Xg, zb=30.0, nz=600, g1=None, g2=None):
    """certify the half for wR in [w1,w2] (absolute), all gam in [0, alpha0], all l >= 40."""
    wR = arb((w1 + w2) / 2, (w2 - w1) / 2 * 1.0000001)
    if g1 is None:
        gam = arb(CB.ALPHA0.mid() / 2, (CB.ALPHA0 / 2).upper() * 1.0000001)
    else:
        gam = arb((g1 + g2) / 2, (g2 - g1) / 2 * 1.0000001)
    w = acb(wR, -gam)
    if side == "L":
        smax = 2 * KP / (CL.L0 + 2 * KP)
    else:
        smax = 2 * KC / (CL.L0 / (RR.RC * RR.RC) - 2 * KC / RR.RC)
    sig = arb(smax.mid() / 2, (smax / 2).upper() * 1.0000001)       # [0, sigma_max]
    I = acb(0, 1)
    A = -I * w / (2 * KP); Bc = -I * w / (2 * KC)
    d, betas = series_scaled(side, w, sig)
    z = acb(za)
    y, yz = eval_y(d, betas, z)
    if side == "L":
        ra = acb(RR.RP) + acb(sig) * za
        Fq = CL.Fq_L(ra)
        m = Fq * (A + z * yz / y + acb(sig) * za / ra - acb(sig) * za * Bc / (acb(RR.RC) - ra))
        Q0 = m.real + (gam + eta)          # Re m - g(x_a), g(x_a) = -(gam+eta)
        q_ok = bool(Q0 > 0)
    else:
        rb = acb(RR.RC) - acb(sig) * za
        Fq = CL.Fq_R(rb)
        f_r = -acb(sig) * za * Fq
        m = Fq * (Bc + z * yz / y) + f_r / rb + f_r * A / (rb - acb(RR.RP))
        Q0 = -(m.real - (gam + eta))       # need Re m - g(x_b) < 0, g(x_b) = +(gam+eta)
        q_ok = bool(Q0 > 0)
    # layer: z in [za, zb], intervals in z
    Gm = gam + eta
    nfail = 0; worst = None; first = None
    zs = [za * (zb / za) ** (k / nz) for k in range(nz + 1)]
    ramp_end_ok = False
    for k in range(nz):
        Z = arb((zs[k] + zs[k + 1]) / 2, (zs[k + 1] - zs[k]) / 2 * 1.0000001)
        if side == "L":
            r = acb(RR.RP) + acb(sig) * acb(Z)
            Fq = CL.Fq_L(r)
            V = 2 * KP * (1 - sig) * acb(Z) * Fq / (r * r) + acb(sig) * acb(Z) * Fq * CB.fp_fact(r) / r
        else:
            r = acb(RR.RC) - acb(sig) * acb(Z)
            Fq = CL.Fq_R(r)
            # V = L f/r^2 + f f'/r with f = -sigma z FqR, L sigma = rc^2 (2kc + 2kc sigma/rc)
            V = -(RR.RC * RR.RC) * (2 * KC + 2 * KC * sig / RR.RC) * acb(Z) * Fq / (r * r) - acb(sig) * acb(Z) * Fq * CB.fp_fact(r) / r
        # x - x_a (or x_b - x) as interval: integral dz/(z |Fq|) over [za, Z]; |Fq| bounds over [za, zb]-range
        Fabs_lo = (CL.Fq_L if side == "L" else CL.Fq_R)(acb(RR.RP if side == "L" else RR.RC) + (acb(sig) if side == "L" else -acb(sig)) * acb(arb((za + zb) / 2, (zb - za) / 2))).abs_lower()
        Fabs_hi = (CL.Fq_L if side == "L" else CL.Fq_R)(acb(RR.RP if side == "L" else RR.RC) + (acb(sig) if side == "L" else -acb(sig)) * acb(arb((za + zb) / 2, (zb - za) / 2))).abs_upper()
        lnz = (Z / za).log()
        dx = arb(0).union(arb(0)) + (lnz / Fabs_hi).union(lnz / Fabs_lo)
        t = dx / Xg
        if t.lower() >= 1:
            g = arb(0); gx = arb(0); ramp_end_ok = True
        else:
            tt = t if t.upper() <= 1 else t.union(arb(1))
            tt = tt if tt.lower() >= 0 else tt.union(arb(0))
            phi = 1 - 3 * tt * tt + 2 * tt * tt * tt
            dphi = -6 * tt + 6 * tt * tt
            g = Gm * phi                 # |g|
            gx = -Gm * dphi / Xg         # >= 0 in magnitude terms: d|g|/dx = Gm phi'/Xg <= 0, so B gets  - g^2 - |g_x|
            gx = gx if gx.lower() >= 0 else gx.union(arb(0))
        Bv = V.real - wR * wR + gam * gam - g * g - gx
        if not Bv > 0:
            nfail += 1; first = first or (Z.str(4), CB.LU(Bv))
        worst = Bv if worst is None or Bv.lower() < worst.lower() else worst
    # outer: z >= zb, g = 0 (requires ramp_end_ok): B >= L V0(r_b) - sup|V1| - wR^2 + gam^2
    if side == "L":
        rb_ = acb(RR.RP) + acb(sig) * zb
        LV0 = 2 * KP * (1 - sig) * zb * CL.Fq_L(rb_) / (rb_ * rb_)
    else:
        rb_ = acb(RR.RC) - acb(sig) * zb
        LV0 = -(RR.RC * RR.RC) * (2 * KC + 2 * KC * sig / RR.RC) * zb * CL.Fq_R(rb_) / (rb_ * rb_)
    outer = LV0.real - SV1 - wR * wR
    ok = q_ok and nfail == 0 and ramp_end_ok and bool(outer > 0)
    return dict(side=side, w=[w1 / float(RR.KM.mid()), w2 / float(RR.KM.mid())], za=za, eta=eta, Xg=Xg, ok=ok, Q0=CB.LU(Q0),
                layer_worst=CB.LU(worst), nfail=nfail, ramp_end=ramp_end_ok, outer=CB.LU(outer), first=first)


if __name__ == "__main__":
    km = float(RR.KM.mid()); kp = float(KP.mid()); kc = float(KC.mid())
    side = sys.argv[1]
    wmax = float(sys.argv[2]) * km
    ncell = int(sys.argv[3])
    out = open(f"cert_modeB_{side}_L{CL.L0}.jsonl", "w")
    kap = kp if side == "L" else kc
    ngam = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    a0 = 0.6 * km
    allok = True
    ZB = 30.0 if side == 'L' else min(300.0, 0.05 / float((2 * KC / (CL.L0 / (RR.RC * RR.RC) - 2 * KC / RR.RC)).mid()))
    for i in range(ncell):
        w1, w2 = wmax * i / ncell, wmax * (i + 1) / ncell
        za = max(0.3, 1.5 * (w2 / (2 * kap)) ** 2)
        for jg in range(ngam):
            g1, g2 = a0 * jg / ngam, a0 * (jg + 1) / ngam
            best = None
            XGS = ((0.05, 200.0), (0.05, 400.0), (0.2, 200.0), (0.2, 100.0), (0.05, 100.0)) if side == 'L' else ((0.05, 20.0), (0.05, 10.0), (0.2, 20.0), (0.05, 30.0))
            for (etak, Xg) in XGS:
                r = half_B(side, w1, w2, za, etak * km, Xg, g1=g1, g2=g2, zb=ZB)
                r["gam"] = [g1 / km, g2 / km]
                best = r
                if r["ok"]:
                    break
            allok &= best["ok"]
            out.write(json.dumps(best) + "\n"); out.flush()
            if not best["ok"]:
                print("FAIL", best, flush=True)
    print(side, "ALL PASS" if allok else "SOME FAIL", flush=True)
