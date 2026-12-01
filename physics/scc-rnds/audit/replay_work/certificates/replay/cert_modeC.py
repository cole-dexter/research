"""r19 certificate C-III' (Claude): mode-C half paths, uniform in l >= 40, for y-cells (E = wR^2/L in [E1,E2]).
Each half is certified separately (they meet at r_ph on the real axis with theta = 0, g = 0):
  left half (s <= 0): theta = 0 on [-sdL, 0], smoothstep 0 -> thL on [-sdL - rL, -sdL], thL beyond  (dx/ds = e^{i theta}, Im x <= 0)
  right half (s >= 0): theta = 0 on [0, sdR], smoothstep 0 -> thR on [sdR, sdR + rR], thR beyond.
g = 0, so B1 = -2 sqrt(E) gam sin2t <= 0 and only criterion (i) applies: A + h0 min(B1,0) + h0^2 min(C,0) > 0.
Horizon tail: disc around the horizon of radius rho_t = 0.1 E1 / (2 kappa) (left) resp. 0.1 E1 rc^2/(2 kc) (right), checked as a whole
(factored f), theta = th_inf constant there.  Homotopy: half-line crossing check on all balls."""
import math, sys, json, time
from flint import acb, arb, ctx
import rig_ray as RR
import rig_path2 as RP2
import cert_bent as CB

ctx.prec = 128


def ss_piece(a, b, th0, th1, increasing_s=True):
    """smoothstep from th0 at s=a to th1 at s=b (C^1), coefficients in (s - a)."""
    w = b - a; D = th1 - th0
    return (a, b, [th0, arb(0), 3 * D / (w * w), -2 * D / (w * w * w)])


def half_pieces(side, sd, ramp, th_inf, far=1e6):
    sd, ramp, th_inf, far = arb(sd), arb(ramp), arb(th_inf), arb(far)
    z = arb(0)
    if side == "R":
        return [(z, sd, [z]), ss_piece(sd, sd + ramp, z, th_inf), (sd + ramp, far, [th_inf])]
    else:
        # on [-(sd+ramp), -sd]: theta goes from th_inf (at the left end) to 0 (at -sd)
        return [(-far, -(sd + ramp), [th_inf]), ss_piece(-(sd + ramp), -sd, th_inf, z), (-sd, z, [z])]


def half_cell(side, E1, E2, sd, ramp, th_inf, nsub=16):
    pieces = half_pieces(side, sd, ramp, th_inf)
    E = arb((E1 + E2) / 2, (E2 - E1) / 2 * 1.0000001)
    gam = arb(CB.ALPHA0.mid() / 2, (CB.ALPHA0 / 2).upper() * 1.0000001)
    kap = RR.KP if side == "L" else RR.KC
    hz = RR.RP if side == "L" else RR.RC
    rho_t = 0.1 * E1 / (2 * float(kap.mid())) * (1.0 if side == "L" else 4.0)
    direction = -1 if side == "L" else 1
    steps, fin = RP2.path_tube(pieces, direction, 1e6, horizon_disc=(hz, rho_t), max_steps=60000)
    if not fin[3]:
        return dict(ok=False, reason="did not reach horizon disc")
    nfail = 0; worst = None; where = None; hom_bad = 0
    r0 = -(RR.RM + RR.RP + RR.RC)
    hl = [(0.95, True), (0.0, True), (float(r0.mid()), True)] if side == "L" else [(1.0, False), (0.95, False), (0.0, False), (float(r0.mid()), False)]
    for st in steps:
        for (S, R) in RP2.sub_eval(st, nsub):
            th, thp = RP2.theta_eval(pieces, S)
            c2, s2 = (2 * th).cos(), (2 * th).sin()
            v0 = CB.V0c(R); v1 = CB.V1c(R)
            A = c2 * (v0.real - E) - s2 * v0.imag
            B1 = -2 * E.sqrt() * gam * s2
            C = c2 * (v1.real + gam * gam) - s2 * v1.imag - thp * thp / 4
            ok, m = CB.criterion(A, B1, C)
            if not ok:
                nfail += 1
                if where is None:
                    where = (S.str(5), R.str(5), CB.LU(A), CB.LU(B1), CB.LU(C))
            if worst is None or m.lower() < worst.lower():
                worst = m
            for (p, up) in hl:
                if R.real.lower() <= p <= R.real.upper():
                    if (up and not (R.imag.upper() < 0)) or ((not up) and not (R.imag.lower() > 0)):
                        hom_bad += 1
    # tail disc
    Dd = RR.disc(acb(hz), arb(rho_t))
    thv = arb(th_inf)
    c2, s2 = (2 * thv).cos(), (2 * thv).sin()
    v0 = CB.f_fact(Dd) / (Dd * Dd); v1 = CB.f_fact(Dd) * CB.fp_fact(Dd) / Dd
    A = c2 * (v0.real - E) - s2 * v0.imag
    B1 = -2 * E.sqrt() * gam * s2
    C = c2 * (v1.real + gam * gam) - s2 * v1.imag
    okt, mt = CB.criterion(A, B1, C)
    if not okt:
        nfail += 1; where = where or ("tail", CB.LU(A), CB.LU(B1), CB.LU(C))
    return dict(ok=(nfail == 0 and hom_bad == 0), nfail=nfail, hom_bad=hom_bad, worst=CB.LU(worst), first_fail=where, steps=len(steps),
                params=dict(sd=sd, ramp=ramp, th_inf=th_inf), rho_t=rho_t)


if __name__ == "__main__":
    OM2 = float(CB.OM2.mid())
    y1, y2 = float(sys.argv[1]), float(sys.argv[2])
    E1, E2 = y1 * y1 * OM2, y2 * y2 * OM2
    for side in ("L", "R"):
        t = time.time()
        r = half_cell(side, E1, E2, float(sys.argv[3]), float(sys.argv[4]), math.radians(float(sys.argv[5])))
        print(side, r, f"{time.time()-t:.1f}s", flush=True)
