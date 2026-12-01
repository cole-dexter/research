"""r19 certificate C-IV (Claude): universal horizon-layer lemma for mode C (small E), uniform in l >= 40.
Left (r+): r - r+ = rho e^Z, Fq(r) = f(r)/(r - r+) = -(Lam/3)(r-rm)(r-rc)(r-r0)/r^2, rho := wR^2/(2 k+ (L + 2 k+)) (r+ = 1).
   V/wR^2 = e^Z (Fq(r)/(2k+)) (1/r^2 + eps f'(r)/r)/(1 + 2 k+ eps),  eps = 1/L.
Right (rc): rc - r = rho e^Z, FqR = f/(r - rc), rho := wR^2 rc^2/(2 kc (L - 2 kc rc)),
   V/wR^2 = e^Z (-FqR(r)/(2kc)) (1/r^2 + eps f'/r)/(1/rc^2 - 2 kc eps/rc).
Z-path (parameter tau >= 0, towards the horizon): Z(0) = Zs (real); arc: dZ/dtau = -e^{i psi}, psi = th_inf tau/T (0<=tau<=T);
straight: psi = th_inf (tau >= T).  Exact direction: left e^{i theta} ~ e^{i psi}/Fq(r), right e^{i theta} ~ -e^{i psi}/FqR(r);
ds/dtau = 1/|Fq|; theta_s^2 = |Fq|^2 (psi' - Im(Fq'(r)/Fq(r) dr/dtau))^2 with dr/dtau = +-rho e^Z dZ/dtau.
B/wR^2 = cos2t (Re v - 1 + a^2) - sin2t (Im v + 2a) - beta^2 theta_s^2/4,  v = V/wR^2, a = gam beta, beta = 1/wR.
Parameters: rho in [0, rho_max], eps in [0, 1/1640], beta in [0, 1/w_min], gam in [0, alpha0].
Tail (Re Z <= Zt on the straight part): whole disc |r - r_h| <= rho_max e^{Zt}.
Outer real segment (theta = 0, g = 0) from r_s = r_h +- rho e^{Zs} to r_ph: B = L V0 + V1 - wR^2 + gam^2 with V0 monotone
(V0' has the sign of -(r^2 - 3Mr + 2Q^2), exact), so B >= L V0(r_s) - sup|V1| - wR^2 > 0 is checked at Z = Zs."""
import math, sys, json
from flint import acb, arb, ctx
import rig_ray as RR
import cert_bent as CB

ctx.prec = 128
KP, KC = RR.KP, RR.KC
R0 = -(RR.RM + RR.RP + RR.RC)
import os
L0 = int(os.environ.get('R19_L0', '1640'))
EPS = arb(1 / (2.0 * L0), 1 / (2.0 * L0) * 1.0000001)   # [0, 1/L0]


def Fq_L(r):
    return -(RR.LAM / 3) * (r - RR.RM) * (r - RR.RC) * (r - R0) / (r * r)


def dFq_L(r):
    P = (r - RR.RM) * (r - RR.RC) * (r - R0)
    dP = (r - RR.RC) * (r - R0) + (r - RR.RM) * (r - R0) + (r - RR.RM) * (r - RR.RC)
    return -(RR.LAM / 3) * (dP / (r * r) - 2 * P / (r * r * r))


def Fq_R(r):
    return -(RR.LAM / 3) * (r - RR.RM) * (r - RR.RP) * (r - R0) / (r * r)


def dFq_R(r):
    P = (r - RR.RM) * (r - RR.RP) * (r - R0)
    dP = (r - RR.RP) * (r - R0) + (r - RR.RM) * (r - R0) + (r - RR.RM) * (r - RR.RP)
    return -(RR.LAM / 3) * (dP / (r * r) - 2 * P / (r * r * r))


def B_over_w2(side, Z, dZ, psi_p, rho, eps, beta, gam):
    I = acb(0, 1)
    eZ = Z.exp()
    if side == "L":
        r = acb(RR.RP) + acb(rho) * eZ
        Fq, dF = Fq_L(r), dFq_L(r)
        v = eZ * (Fq / (2 * KP)) * (1 / (r * r) + acb(eps) * CB.fp_fact(r) / r) / (1 + 2 * KP * eps)
        drdt = acb(rho) * eZ * dZ
        X = dZ * (-1) / Fq          # dx/ds direction (s decreasing along tau): -(dZ/dtau)/Fq
    else:
        r = acb(RR.RC) - acb(rho) * eZ
        Fq, dF = Fq_R(r), dFq_R(r)
        v = eZ * (-Fq / (2 * KC)) * (1 / (r * r) + acb(eps) * CB.fp_fact(r) / r) / (1 / (RR.RC * RR.RC) - 2 * KC * eps / RR.RC)
        drdt = -acb(rho) * eZ * dZ
        X = dZ / Fq                 # dx/ds = dx/dtau = (dZ/dtau)/FqR
    n2 = (X * X.conjugate()).real
    c2 = (X * X).real / n2; s2 = (X * X).imag / n2
    ths = (arb(psi_p) - (dF / Fq * drdt).imag) * (Fq * Fq.conjugate()).real.sqrt()
    a = gam * beta
    val = c2 * (v.real - 1 + a * a) - s2 * (v.imag + 2 * a) - beta * beta * ths * ths / 4
    return val, r


def run(side, rho_max, w_min, Zs=2.5, th_inf_deg=80.0, T=4.5, Zt=-6.0, n_arc=400, n_line=400, rho_sub=4, beta_sub=1):
    th_inf = arb(th_inf_deg) * arb.pi() / 180
    psi_p = th_inf / T
    betas = [arb((k + 0.5) / beta_sub / w_min, 0.5 / beta_sub / w_min * 1.0000001) for k in range(beta_sub)]
    gam = arb(CB.ALPHA0.mid() / 2, (CB.ALPHA0 / 2).upper() * 1.0000001)
    worst = None; nfail = 0; first = None
    rhos0 = [arb(rho_max * (k + 0.5) / rho_sub, rho_max * 0.5 / rho_sub * 1.0000001) for k in range(rho_sub)]
    rhos = [(rh, bt) for rh in rhos0 for bt in betas]
    I = acb(0, 1)
    # arc: Z(tau) = Zs - (e^{i psi(tau)} - 1)/(i psi_p), tau in [0,T]
    for k in range(n_arc):
        tau = arb(T * (k + 0.5) / n_arc, T * 0.5 / n_arc * 1.0000001)
        psi = psi_p * tau
        ep = (I * acb(psi)).exp()
        Z = acb(Zs) - (ep - 1) / (I * acb(psi_p))
        dZ = -ep
        for (rho, beta) in rhos:
            val, r = B_over_w2(side, Z, dZ, psi_p, rho, EPS, beta, gam)
            if not val > 0:
                nfail += 1; first = first or ("arc", tau.str(4), rho.str(3), CB.LU(val))
            worst = val if worst is None or val.lower() < worst.lower() else worst
    # straight part: Z = Z_T - e^{i th_inf} (tau - T), until Re Z <= Zt
    ZT = acb(Zs) - ((I * acb(th_inf)).exp() - 1) / (I * acb(psi_p))
    e_inf = (I * acb(th_inf)).exp()
    tmax = float(((ZT.real - Zt) / e_inf.real).upper())
    for k in range(n_line):
        t = arb(tmax * (k + 0.5) / n_line, tmax * 0.5 / n_line * 1.0000001)
        Z = ZT - e_inf * acb(t)
        for (rho, beta) in rhos:
            val, r = B_over_w2(side, Z, -e_inf, arb(0), rho, EPS, beta, gam)
            if not val > 0:
                nfail += 1; first = first or ("line", t.str(4), rho.str(3), CB.LU(val))
            worst = val if worst is None or val.lower() < worst.lower() else worst
    # tail: Re Z <= Zt along the straight line: e^Z ranges over the disc |e^Z| <= e^{Zt} -> evaluate with eZ as a disc
    eZt = math.exp(Zt)
    eZdisc = acb(arb(0, eZt), arb(0, eZt))
    for (rho, beta) in rhos:
        Zball = None
        # use v-formula with eZ replaced by the disc: implement by a log-free variant
        I = acb(0, 1)
        if side == "L":
            r = acb(RR.RP) + acb(rho) * eZdisc
            Fq, dF = Fq_L(r), dFq_L(r)
            v = eZdisc * (Fq / (2 * KP)) * (1 / (r * r) + acb(EPS) * CB.fp_fact(r) / r) / (1 + 2 * KP * EPS)
            drdt = acb(rho) * eZdisc * (-e_inf); X = e_inf / Fq
        else:
            r = acb(RR.RC) - acb(rho) * eZdisc
            Fq, dF = Fq_R(r), dFq_R(r)
            v = eZdisc * (-Fq / (2 * KC)) * (1 / (r * r) + acb(EPS) * CB.fp_fact(r) / r) / (1 / (RR.RC * RR.RC) - 2 * KC * EPS / RR.RC)
            drdt = -acb(rho) * eZdisc * (-e_inf); X = -e_inf / Fq
        n2 = (X * X.conjugate()).real
        c2 = (X * X).real / n2; s2 = (X * X).imag / n2
        ths = (-(dF / Fq * drdt).imag) * (Fq * Fq.conjugate()).real.sqrt()
        a = gam * beta
        val = c2 * (v.real - 1 + a * a) - s2 * (v.imag + 2 * a) - beta * beta * ths * ths / 4
        if not val > 0:
            nfail += 1; first = first or ("tail", rho.str(3), CB.LU(val))
        worst = val if val.lower() < worst.lower() else worst
    # outer real segment at Z = Zs: need L V0(r_s) - sup|V1| - wR^2 > 0, i.e. (V0 part)/wR^2 > 1 + sup|V1| beta^2
    S_V1 = arb("0.0035")   # sup |V1| on [r+, rc] (checked below by intervals)
    eZs = acb(arb(Zs).exp())
    outer_ok = True
    for (rho, beta) in rhos:
        if side == "L":
            r = acb(RR.RP) + acb(rho) * eZs
            v0part = eZs * (Fq_L(r) / (2 * KP)) * (1 / (r * r)) / (1 + 2 * KP * EPS)     # L V0 / wR^2 at r_s
        else:
            r = acb(RR.RC) - acb(rho) * eZs
            v0part = eZs * (-Fq_R(r) / (2 * KC)) * (1 / (r * r)) / (1 / (RR.RC * RR.RC) - 2 * KC * EPS / RR.RC)
        m = v0part.real - 1 - S_V1 * beta * beta - (beta * gam) * 0
        if not m > 0:
            outer_ok = False; nfail += 1; first = first or ("outer", rho.str(3), CB.LU(m))
    return dict(side=side, rho_max=rho_max, w_min=w_min, Zs=Zs, th_inf=th_inf_deg, T=T, Zt=Zt, nfail=nfail, worst=CB.LU(worst), first_fail=first)


def sup_V1():
    """rigorous sup |V1| = |f f'/r| on [r+, rc] (real), by subdivision."""
    best = arb(0)
    n = 4000
    for k in range(n):
        r = acb(arb(1 + (k + 0.5) / n, 0.5 / n * 1.0000001))
        v = (CB.f_fact(r) * CB.fp_fact(r) / r).abs_upper()
        best = v if v > best else best
    return best


if __name__ == "__main__":
    print("sup|V1| on [r+, rc] <=", sup_V1().str(6))
    km = float(RR.KM.mid())
    rm = float(sys.argv[1]) if len(sys.argv) > 1 else 2e-4
    print(run("L", rho_max=rm, w_min=2 * km, beta_sub=1), flush=True)
    for (Zs, T, th) in ((3.5, 6.0, 80.0), (3.5, 8.0, 85.0), (2.5, 6.0, 80.0)):
        r = run("R", rho_max=rm, w_min=5 * km, Zs=Zs, T=T, th_inf_deg=th, beta_sub=4)
        print(r, flush=True)
        if r["nfail"] == 0:
            break
