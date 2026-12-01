"""(b) layer lemma (left: r = r_+ + rho e^Z ; right: r = r_c - rho e^Z), explicit paths, g = 0.
Verifies on boxes  tau x rho in [0,rho_max] x eps in [0,1/110] x b=1/wR in [0,1/w_min] x gamma in [0,a0]:
   cos2th (Re v - 1 + a^2) - sin2th (Im v + 2a) - b^2 th_s^2/4 > 0,    a = gamma b,
on the arc, the straight segment down to Re Z = Zt, and the whole disc |e^Z| <= e^{Zt};
plus the outer real segment inequality, sup|V1| on [r_+, r_c], path inside D(r_h, .), q > 0.
theta_inf = 4 pi/9 (exactly 80 degrees; the paper uses the double nearest to it)."""
import json, time
from core import *

t0 = time.time()
ctx.prec = PREC_CHK
c = consts()
kp, kc, km, a0 = c['kp'], c['kc'], c['km'], c['a0']
I = acb(0, 1)


def sup_absV1():
    """rigorous upper bound of |V1| = |f f'/r| on [1,2] by subdivision"""
    n = 4000
    best = arb(0)
    for j in range(n):
        x = interval(1 + Q_(j, n).p / arb(Q_(j, n).q), 1 + arb(j + 1) / n)
        v = abs((f_c(acb(x)) * fprime_c(acb(x)) / acb(x)).real)
        if v.upper() > best:
            best = v.upper()
    return best


SUPV1 = sup_absV1()
print('sup |V1| on [r+,rc] <=', SUPV1.str(12), ' (paper: 0.00118874)')


def run(side, rho_max, wmin_over_km, Zs, T, Zt, n_rho, n_b):
    thinf = 4 * arb.pi() / 9
    psip = thinf / A(T)
    eps = interval(0, 1 / arb(110))
    bmax = 1 / (A(wmin_over_km) * km)
    gam = interval(0, a0)
    ZT = A(Zs) - ((I * acb(thinf)).exp() - 1) / (I * acb(psip))      # Z at tau = T
    cth = thinf.cos()
    tau_t = A(T) + (ZT.real - A(Zt)) / cth
    tau_t = arb(float(tau_t.upper()) + 1e-9)                         # any tau_t with Re Z <= Zt
    reZ_t = ZT.real - cth * (tau_t - A(T))
    assert bool(reZ_t <= A(Zt))
    nfail = 0
    worst = None
    nbox = 0

    def Zof(tau, arcpart):
        if arcpart:
            return A(Zs) - ((I * acb(psip * tau)).exp() - 1) / (I * acb(psip)), psip * tau, psip
        return ZT - (I * acb(thinf)).exp() * acb(tau - A(T)), thinf, arb(0)

    def ineq(eZ, psi, psipr, rho, b):
        """lower bound of the inequality's LHS on the box (arb), given enclosure eZ of e^Z"""
        if side == 'L':
            r = 1 + acb(rho) * eZ
            Fq, Fqp = Fq_plus(r), Fq_plus_prime(r)
            drdtau = -acb(rho) * eZ * (I * acb(psi)).exp()
            v = eZ * (Fq / (2 * kp)) * (1 / (r * r) + eps * fprime_c(r) / r) / (1 + 2 * kp * eps)
        else:
            r = 2 - acb(rho) * eZ
            Fq, Fqp = Fq_c(r), Fq_c_prime(r)
            drdtau = acb(rho) * eZ * (I * acb(psi)).exp()
            v = eZ * (-Fq / (2 * kc)) * (1 / (r * r) + eps * fprime_c(r) / r) / (arb(1) / 4 - kc * eps)
        w = (2 * I * acb(psi)).exp() * Fq.conjugate() / Fq          # e^{2 i theta}
        c2, s2 = w.real, w.imag
        absFq2 = Fq.real * Fq.real + Fq.imag * Fq.imag
        dth = psipr - (Fqp / Fq * drdtau).imag
        ths2 = absFq2 * dth * dth
        a = gam * b
        val = c2 * (v.real - 1 + a * a) - s2 * (v.imag + 2 * a) - b * b * ths2 / 4
        return val

    rho_boxes = [interval(A(rho_max) * j / n_rho, A(rho_max) * (j + 1) / n_rho) for j in range(n_rho)]
    b_boxes = [interval(bmax * j / n_b, bmax * (j + 1) / n_b) for j in range(n_b)]
    segs = [(arb(0), A(T), True), (A(T), tau_t, False)]
    for rho in rho_boxes:
        for b in b_boxes:
            for (ta, tb, arcpart) in segs:
                stack = [(ta, tb, 0)]
                while stack:
                    x, y, d = stack.pop()
                    tau = x.union(y)
                    Z, psi, psipr = Zof(tau, arcpart)
                    val = ineq(Z.exp(), psi, psipr, rho, b)
                    nbox += 1
                    if val.is_finite() and bool(val > 0):
                        lw = val.lower()
                        worst = lw if worst is None else min(worst, lw)
                        continue
                    if d >= 30:
                        nfail += 1
                        if nfail < 4:
                            print('FAIL box', side, tau, rho, b, val, Z, flush=True)
                        continue
                    m = arb(((x + y) / 2).mid())
                    stack.append((x, m, d + 1)); stack.append((m, y, d + 1))
            # far tail: |e^Z| <= e^{Zt}
            eZ = square(arb(0), A(Zt).exp())
            val = ineq(eZ, thinf, arb(0), rho, b)
            nbox += 1
            if val.is_finite() and bool(val > 0):
                worst = min(worst, val.lower())
            else:
                nfail += 1
                print('FAIL tail', side, rho, b, val, eZ, flush=True)
    # outer segment
    outer_worst = None
    for rho in rho_boxes:
        if side == 'L':
            rs = 1 + rho * A(Zs).exp()
            lv = A(Zs).exp() * (Fq_plus(acb(rs)).real / (2 * kp)) / (rs * rs) / (1 + 2 * kp * eps)
            mono = bool(rs < c['rP'])   # rs >= r_+ since rho >= 0 by definition
        else:
            rs = 2 - rho * A(Zs).exp()
            lv = A(Zs).exp() * (-Fq_c(acb(rs)).real / (2 * kc)) / (rs * rs) / (arb(1) / 4 - kc * eps)
            mono = bool(rs > c['rP'])   # rs <= r_c since rho >= 0
        val = lv - 1 - SUPV1 * bmax * bmax
        if not (mono and bool(val > 0)):
            nfail += 1
        outer_worst = val.lower() if outer_worst is None else min(outer_worst, val.lower())
    # path inside D_h : |r - r_h| <= rho_max e^{Zs} (Re Z <= Zs on the whole path: dRe Z/dtau = -cos psi < 0)
    reach = A(rho_max) * A(Zs).exp()
    Dr = A(Q_(1, 20)) if side == 'L' else arb(1)
    inD = bool(reach < Dr) and bool(thinf < arb.pi() / 2)
    # endpoint decay: q = wR sin(thinf) - gamma cos(thinf) > 0 for wR >= w_min
    q = A(wmin_over_km) * km * thinf.sin() - a0 * cth
    rec = dict(side=side, rho_max=rho_max, w_min_over_km=wmin_over_km, Zs=Zs, T=T, Zt=Zt, n_rho=n_rho, n_b=n_b,
               nbox=nbox, nfail=nfail, worst_lower=float(worst), outer_worst_lower=float(outer_worst),
               reach=float(reach.upper()), inD=inD, q_lower_over_km=float((q / km).lower()),
               ok=(nfail == 0 and inD and bool(q > 0)))
    print(rec, flush=True)
    return rec


recs = [run('L', Q_(2, 10000), 2, 2.5, 4.5, -6.0, 4, 2),
        run('R', Q_(2, 1000), 5, 3.5, 6.0, -6.0, 8, 4)]
ok = all(r['ok'] for r in recs)
for r in recs:
    r['rho_max'] = str(r['rho_max'])
json.dump(dict(supV1=SUPV1.str(12), records=recs, all_ok=ok, secs=time.time() - t0),
          open('../logs/cert_layer.json', 'w'), indent=1)
print('ALL OK' if ok else 'SOME FAIL', 'secs %.1f' % (time.time() - t0))
