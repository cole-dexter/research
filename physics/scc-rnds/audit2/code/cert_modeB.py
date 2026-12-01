"""(b) mode B: real-axis Frobenius start (Prop. 3.4(3)), small omega_R, uniform in L >= 110.
Own implementation.  Boxes in (w, g) = (omega_R, gamma)/kappa_-; sigma in [0, sigma_max].
For each box:  (1) y(z_a) != 0 and  Re m_L + gamma + eta > 0   (right: Re m_R - (gamma+eta) < 0);
               (2) V - wR^2 + gamma^2 - g^2 - g_x > 0 on z in [z_a, z_b], ramp ends inside;
               (3) outer: L V0(r_b) - sup|V1| - wR^2 > 0 (V0 monotone between horizon and r_P).
usage: cert_modeB.py L|R
"""
import sys, json, time
from flint import fmpq_poly
from core import *

t0 = time.time()
ctx.prec = PREC_CHK
I = acb(0, 1)
SUPV1 = None

# ---------------------------------------------------------------- exact polynomials in r
X = fmpq_poly([0, 1])
DELTA = -LAM3 * (X - RM) * (X - RP) * (X - RC) * (X - R0)
PD = -LAM3 * (X - RM) * (X - R0)
D_over_p = -LAM3 * (X - RM) * (X - RC) * (X - R0)      # Delta/(r - r_+)
D_over_c = -LAM3 * (X - RM) * (X - RP) * (X - R0)      # Delta/(r - r_c)
HH = D_over_p / (2 * KP) + D_over_c / (2 * KC)
num = X ** 4 - HH * HH
den = (X - RP) * (X - RC)
QQ = num // den
assert QQ * den == num                                   # exact divisibility
P2 = PD * DELTA
P1A = PD * DELTA.derivative()
PDH = PD * HH
PDHP = PD * HH.derivative()
assert HH(RP) == 1 and HH(RC) == -4


def shifted(side):
    """coefficient lists (fmpq) in t, r = 1 + t (L) or r = 2 - t (R); first-derivative terms get the sign"""
    sub = fmpq_poly([1, 1]) if side == 'L' else fmpq_poly([2, -1])
    sg = 1 if side == 'L' else -1
    comp = lambda P: [c for c in P(sub).coeffs()]
    return dict(p2=comp(P2), p1a=[sg * c for c in comp(P1A)], pdh=[sg * c for c in comp(PDH)],
                pdhp=comp(PDHP), q=comp(QQ), pd=comp(PD))


SH = {s: shifted(s) for s in 'LR'}
for s in 'LR':
    assert SH[s]['p2'][0] == 0 and SH[s]['p2'][1] != 0


def frob(side, om, sig, za, N=40, q=None):
    """enclosures of y(z_a) and (z y_z)(z_a) for omega in box `om` (acb), sigma in `sig` (arb >= 0),
    z_a exact.  Returns (y, zyz) or None if the majorant test fails."""
    P = SH[side]
    kh = A(KP) if side == 'L' else A(KC)
    Lsig = 2 * kh * (1 - sig) if side == 'L' else 8 * kh + 4 * kh * sig
    p2 = [A(c) for c in P['p2']]
    p1 = [acb(A(a)) - 2 * I * om * A(b) for a, b in zip(P['p1a'], P['pdh'])]
    npd = len(P['pd'])
    # e_j = sigma^{j+1} * (-i om (PdH')_j + om^2 q_j) - (L sigma) sigma^j Pd_j ,  j = 0..4
    e = []
    for j in range(5):
        t1 = (-I * om * A(P['pdhp'][j]) if j < len(P['pdhp']) else 0) + (om * om * A(P['q'][j]) if j < len(P['q']) else 0)
        sj = arb(1)
        for _ in range(j):
            sj = sj * sig
        t2 = Lsig * sj * A(P['pd'][j]) if j < npd else 0
        e.append(acb(t1) * sj * sig - t2)
    spow = [arb(1)]
    for j in range(1, 8):
        spow.append(spow[-1] * sig)
    ratio = p1[0] / p2[1]                      # = 1 + nu
    if not bool(ratio.real > 0):
        return None
    d = [acb(1)]
    for n in range(0, N):
        acc = acb(0)
        for j in range(2, 7):
            m = n + 2 - j
            if m >= 0 and j < len(p2):
                acc += p2[j] * spow[j - 1] * (m * (m - 1)) * d[m]
        for j in range(1, 6):
            m = n + 1 - j
            if m >= 0 and j < len(p1):
                acc += p1[j] * spow[j] * m * d[m]
        for j in range(0, 5):
            m = n - j
            if m >= 0:
                acc += e[j] * d[m]
        d.append(-acc / (p2[1] * (n + 1) * (n + ratio)))
    # majorant for n > N
    if q is None:
        q = arb(1) / 50
    su = arb(sig.upper())
    x = su / q
    xp = [arb(1)]
    for j in range(1, 8):
        xp.append(xp[-1] * x)
    rr = ratio.real.lower()
    S1 = sum((abs(p2[j]).upper() * xp[j - 1] for j in range(2, len(p2))), arb(0))
    S2 = sum((abs(p1[j]).upper() * xp[j] for j in range(1, len(p1))), arb(0)) / (N + rr)
    qp = q
    S3 = arb(0)
    for j in range(5):
        S3 += abs(e[j]).upper() / qp
        qp = qp * q
    S3 = S3 / ((N + 1) * (N + rr))
    Phi = (S1 + S2 + S3) / abs(p2[1]).lower()
    if not bool(Phi <= 1):
        return None
    M = arb(0)
    qm = q ** (N - 4) if False else None
    qpow = arb(1)
    for _ in range(N - 4):
        qpow = qpow * q
    for m in range(N - 4, N + 1):
        v = abs(d[m]).upper() / qpow
        if not v.is_finite():
            return None
        M = max(M, v)
        qpow = qpow * q
    z = A(za)
    xz = q * z
    if not bool(xz < 1):
        return None
    xzN = arb(1)
    for _ in range(N + 1):
        xzN = xzN * xz
    tail0 = M * xzN / (1 - xz)
    tail1 = M * xzN * ((N + 1) - N * xz) / ((1 - xz) * (1 - xz))
    y = acb(0); zy = acb(0)
    zp = arb(1)
    for n in range(N + 1):
        y += d[n] * zp
        zy += n * d[n] * zp
        zp = zp * z
    eb = lambda t: acb(arb(0, float(t.upper()) * (1 + 1e-12)), arb(0, float(t.upper()) * (1 + 1e-12)))
    return y + eb(tail0), zy + eb(tail1)


def phi_bounds(tlo, thi):
    """for t in [tlo, thi] (floats/arb lower/upper, 0 <= tlo): upper bounds of phi(t)^2 and 6t(1-t) on [0,1]"""
    if bool(tlo >= 1):
        return arb(0), arb(0)
    a = max(tlo, arb(0))
    ph = 1 - 3 * a * a + 2 * a * a * a          # phi decreasing on [0,1]: sup = phi(a)
    b = min(thi, arb(1))
    if bool(a <= arb(1) / 2) and bool(b >= arb(1) / 2):
        bump = arb(3) / 2
    elif bool(b < arb(1) / 2):
        bump = 6 * b * (1 - b)
    elif bool(a > arb(1) / 2):
        bump = 6 * a * (1 - a)
    else:
        bump = arb(3) / 2
    return ph * ph, bump


def check_box(side, w1, w2, g1, g2, eta_over_km, Xg, za=None, zb=None, nlayer=400, verbose=False):
    c = consts()
    km = c['km']
    kh = A(KP) if side == 'L' else A(KC)
    if side == 'L':
        smax = 2 * kh / (110 + 2 * kh)
    else:
        smax = 2 * kh / (arb(110) / 4 - kh)
    sig = interval(0, smax)
    wR = interval(A(w1) * km, A(w2) * km)
    gam = interval(A(g1) * km, A(g2) * km)
    om = acb(wR, -gam)
    eta = A(eta_over_km) * km
    if za is None:
        zaf = max(0.3, 1.5 * float(((A(w2) * km / (2 * kh)) ** 2).upper()))
        za = Q_(int(zaf * 1000) + 1, 1000)
    if zb is None:
        zb = Q_(30) if side == 'L' else Q_(min(30000, int(0.05 / float(smax.upper()) * 100)), 100)
    res = dict(side=side, w=[str(w1), str(w2)], g=[str(g1), str(g2)], eta_over_km=str(eta_over_km), Xg=str(Xg),
               za=str(za), zb=str(zb))
    fr = None
    for qq in (50, 20, 10, 5):
        fr = frob(side, om, sig, za, q=arb(1) / qq)
        if fr is not None:
            break
    if fr is None:
        res.update(ok=False, why='majorant')
        return res
    y, zy = fr
    if y.contains(0) or not y.is_finite():
        res.update(ok=False, why='y contains 0')
        return res
    # m = f/r - i om H/r^2 + Fq * z y_z / y  at  r_a
    ta = sig * A(za)
    ra = (1 + ta) if side == 'L' else (2 - ta)
    rac = acb(ra)
    Fq = Fq_plus(rac) if side == 'L' else Fq_c(rac)
    fa = f_c(rac)
    Hval = acb(0)
    for cf in reversed(HH.coeffs()):
        Hval = Hval * rac + A(cf)
    m = fa / rac - I * om * Hval / (rac * rac) + Fq * zy / y
    if side == 'L':
        Q0 = m.real + gam + eta
        okQ = bool(Q0 > 0)
    else:
        Q0 = m.real - (gam + eta)
        okQ = bool(Q0 < 0)
    res['Q0'] = [float(Q0.lower()), float(Q0.upper())]
    if not okQ:
        res.update(ok=False, why='Q0')
        return res
    # ---- layer z in [za, zb]
    zaA, zbA = A(za), A(zb)
    ratio = (zbA / zaA).log() / nlayer
    Lsig = 2 * kh * (1 - sig) if side == 'L' else 8 * kh + 4 * kh * sig
    Xlo = arb(0); Xhi = arb(0)        # bounds for |x - x_a| at left end of the piece
    ramp_done = False
    worst = None
    ge = gam + eta
    for k in range(nlayer):
        z1 = zaA * (ratio * k).exp()
        z2 = zaA * (ratio * (k + 1)).exp() if k < nlayer - 1 else zbA
        z = z1.union(z2)
        t = sig * z
        r = acb((1 + t) if side == 'L' else (2 - t))
        Fqz = (Fq_plus(r) if side == 'L' else -Fq_c(r)).real      # positive
        if not bool(Fqz > 0):
            res.update(ok=False, why='Fq sign')
            return res
        fp = fprime_c(r).real
        rr = r.real
        if side == 'L':
            V = z * Fqz * (Lsig / (rr * rr) + sig * fp / rr)
        else:
            V = z * Fqz * (Lsig / (rr * rr) + sig * fp / rr)
        dX = (z2 / z1).log() / Fqz
        Xlo2 = Xlo + dX.lower(); Xhi2 = Xhi + dX.upper()
        if ramp_done:
            g2_, gx = arb(0), arb(0)
        else:
            p2_, bump = phi_bounds(Xlo / A(Xg), Xhi2 / A(Xg))
            g2_ = ge * ge * p2_
            gx = ge * bump / A(Xg)
        val = V - wR * wR + gam * gam - g2_ - gx
        if not (val.is_finite() and bool(val > 0)):
            res.update(ok=False, why='layer z~%.3f val %s' % (float(z.mid()), val.str(5)))
            return res
        worst = val.lower() if worst is None else min(worst, val.lower())
        Xlo, Xhi = Xlo2, Xhi2
        if bool(Xlo / A(Xg) >= 1):
            ramp_done = True
    if not ramp_done:
        res.update(ok=False, why='ramp does not end in layer')
        return res
    # ---- outer
    tb = sig * zbA
    rb = (1 + tb) if side == 'L' else (2 - tb)
    Fqb = (Fq_plus(acb(rb)) if side == 'L' else -Fq_c(acb(rb))).real
    LV0 = Lsig * zbA * Fqb / (rb * rb)
    outer = LV0 - SUPV1 - wR * wR
    mono = bool(rb < c['rP']) if side == 'L' else bool(rb > c['rP'])
    if not (mono and bool(outer > 0)):
        res.update(ok=False, why='outer')
        return res
    res.update(ok=True, layer_worst=float(worst), outer=float(outer.lower()))
    return res


def sup_absV1():
    n = 4000
    best = arb(0)
    for j in range(n):
        x = (1 + arb(j) / n).union(1 + arb(j + 1) / n)
        v = abs((f_c(acb(x)) * fprime_c(acb(x)) / acb(x)).real)
        best = max(best, v.upper())
    return best


def main():
    global SUPV1
    side = sys.argv[1]
    SUPV1 = sup_absV1()
    wtop = 20 if side == 'L' else 52          # in units of kappa_-/10
    etas = [Q_(1, 5), Q_(1, 20)] if side == 'L' else [Q_(1, 20), Q_(1, 5)]
    Xg = 100 if side == 'L' else 20
    out = open('../logs/cert_modeB_%s.jsonl' % side, 'w')
    nbox = 0; nfail = 0
    for iw in range(wtop):
        for ig in range(6):
            work = [(Q_(iw, 10), Q_(iw + 1, 10), Q_(ig, 10), Q_(ig + 1, 10), 0)]
            while work:
                w1, w2, g1, g2, dep = work.pop()
                rec = None
                for eta in etas:
                    rec = check_box(side, w1, w2, g1, g2, eta, Xg)
                    if rec['ok']:
                        break
                if rec['ok']:
                    nbox += 1
                    rec['depth'] = dep
                    out.write(json.dumps(rec) + '\n')
                    continue
                if dep >= 4:
                    nfail += 1
                    rec['depth'] = dep
                    out.write(json.dumps(rec) + '\n')
                    print('FAIL', rec, flush=True)
                    continue
                wm, gm = (w1 + w2) / 2, (g1 + g2) / 2
                for (a, b) in ((w1, wm), (wm, w2)):
                    for (cc, dd) in ((g1, gm), (gm, g2)):
                        work.append((a, b, cc, dd, dep + 1))
        print('w in [%d,%d]/10 done: boxes so far %d, fails %d, %.1fs' % (iw, iw + 1, nbox, nfail, time.time() - t0), flush=True)
    out.write(json.dumps(dict(all_ok=(nfail == 0), nbox=nbox, nfail=nfail, secs=time.time() - t0)) + '\n')
    print('ALL OK' if nfail == 0 else 'SOME FAIL', 'boxes', nbox, 'secs %.1f' % (time.time() - t0))


if __name__ == '__main__':
    main()
