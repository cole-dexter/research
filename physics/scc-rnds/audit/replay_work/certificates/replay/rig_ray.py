"""Validated integration of the complex r_* ray  dr/dx = f(r),  x = x_ph + s e^{i theta}  (Claude, r19 phase 3).
Rigour: for a step centred at r_k, if h * sup_{|r-r_k|<=rho} |f(r)| <= rho then the solution r(tau) (tau complex, |tau|<=h,
dx = e^{i theta} dtau) exists and |r - r_k| <= rho there (complex Picard); hence the Taylor coefficients of r - r_k satisfy
|a_j| <= rho / h^j (Cauchy), and for real tau in [0, t], t < h, the truncation error after degree N is <= rho (t/h)^{N+1}/(1 - t/h).
Taylor coefficients are computed with power-series arithmetic (acb_series) by Picard iteration (exact up to ball rounding).
Tails: once |r - r_h| <= rho_t, the disc lemma (checked by ball evaluation on the whole disc) gives monotone approach to the
horizon and lets B be checked on the disc in one evaluation.

Usage (as library): ray_tube(theta, direction) -> list of (s0, s1, ball) covering the path, plus tail discs.
"""
from flint import acb, arb, acb_series, ctx
from fractions import Fraction as Fr
import math

ctx.prec = 128
ctx.cap = 80   # python-flint caps series length at ctx.cap (default 10): must exceed N+3
Q = lambda p, q: arb(p) / arb(q)
LAM, M, Q2 = Q(1200, 4301), Q(6903, 8602), Q(3002, 4301)
RM, RP, RC = Q(19, 20), arb(1), arb(2)
KM, KP, KC = Q(20580, 1552661), Q(9, 782), Q(147, 2024)


def f(r):
    return 1 - 2 * M / r + Q2 / (r * r) - LAM * r * r / 3


def fp(r):
    return 2 * M / (r * r) - 2 * Q2 / (r * r * r) - 2 * LAM * r / 3


def fp_c(r):
    return 2 * M / (r * r) - 2 * Q2 / (r * r * r) - 2 * LAM * r / 3


def V(r, L):
    return f(r) * (L / (r * r) + fp(r) / r)


def disc(c, rho):
    """acb ball containing the closed disc D(c, rho)."""
    return acb(arb(c.real.mid(), rho), arb(c.imag.mid(), rho)) + (c - acb(c.real.mid(), c.imag.mid()))


def taylor_coeffs(rk, e, N):
    """Taylor coefficients of r(tau) solving dr/dtau = e f(r), r(0)=rk, to degree N (Picard on series)."""
    prec_series = N + 3          # two guard terms: truncation in division/integral would otherwise drop the top coefficient
    r = acb_series([rk], prec=prec_series)
    for _ in range(N + 3):
        rr = r
        fr = 1 - 2 * M / rr + Q2 / (rr * rr) - LAM * rr * rr / 3
        integ = (fr * e).integral()
        r = acb_series([rk], prec=prec_series) + integ
    return [r.coeffs()[j] if j < len(r.coeffs()) else acb(0) for j in range(N + 1)]


def step(rk, e, rho, N=24, frac=0.5):
    """one validated step. rk is a ball; the series is computed from its exact midpoint c, and the initial uncertainty
    rad(rk) is propagated with the one-sided Lipschitz bound |dr(t)| <= |dr(0)| exp(t * max(0, sup_D Re(e f'(r)))) (Groenwall),
    valid as long as all trajectories stay in D = D(c, rho) (ensured by h * sup_D|f| <= rho - rad(rk)).
    returns (t, enclosure ball of r(tau) for tau in [0,t], new centre ball)."""
    if isinstance(rk, tuple):
        c, r0 = rk                      # exact centre and scalar radius (disc state; avoids the sqrt(2) box inflation)
    else:
        c = acb(rk.mid()); r0 = (rk - c).abs_upper()
    rk = acb(arb(c.real.mid(), r0), arb(c.imag.mid(), r0))   # box containing the disc, for |f| lower bounds only
    D = disc(c, rho)
    Mf = (f(c).abs_upper() + fp_c(D).abs_upper() * rho).upper()
    room = rho - r0
    assert room > 0
    h = arb((room / Mf).lower())
    t = arb((h * frac).lower())
    a = taylor_coeffs(c, e, N)
    q = t / h
    tail = (rho * q ** (N + 1) / (1 - q)).upper()
    lip = (e * fp_c(D)).real.upper()
    G = (t * (lip if lip > 0 else arb(0))).exp().upper()   # factor on [0,t]
    Gend = (t * lip).exp().upper()                           # factor at tau = t (may contract)
    T = acb(arb(t.mid() / 2, (t / 2).upper() * 1.0000001))
    poly = acb(0)
    for j in range(N, -1, -1):
        poly = poly * T + a[j]
    errw = (tail + r0 * G).upper()
    encl = poly + acb(arb(0, errw), arb(0, errw))          # crude (Groenwall) enclosure of all trajectories on [0,t]
    pe = acb(0)
    for j in range(N, -1, -1):
        pe = pe * acb(t) + a[j]
    # sharp propagation for the autonomous scalar flow: d r(t)/d r0 = f(r(t))/f(r0), hence
    # |r(t; z) - r(t; c)| <= |z - c| * sup_{z in rk} |f(r(t; z))| / inf_{rk} |f|, and r(t; z) lies in the crude end ball.
    fl = f(rk).abs_lower()
    if fl > 0 and r0 > 0:
        crude_end_rad = (tail + r0 * Gend).upper()
        Bend = pe + acb(arb(0, crude_end_rad), arb(0, crude_end_rad))
        Gs = (f(Bend).abs_upper() / fl).upper()
        if Gs < Gend:
            Gend = Gs
    erre = (tail + r0 * Gend).upper()
    pc = acb(pe.mid())
    new = (pc, (erre + (pe - pc).abs_upper()).upper())
    step.last = (a, t, errw)          # coefficients, step length, uniform error (tail + propagated radius) on [0,t]
    return t, encl, new


def ray_tube(theta, direction, rho_rel=0.25, rho_t_p=0.01, rho_t_c=0.02, max_steps=4000, N=24):
    """from r_ph along x = x_ph + direction * s e^{i theta}, s >= 0, until within rho_t of the horizon.
    Returns list of (s_lo, s_hi, ball) and the final tail disc (centre horizon, radius rho_t)."""
    rph = (3 * M + (9 * M * M - 8 * Q2).sqrt()) / 2
    e = acb(arb(theta).cos(), arb(theta).sin()) * direction
    rk = (acb(rph.mid()), (rph - arb(rph.mid())).abs_upper())
    s = arb(0)
    tube = []
    horizon, rho_t = (RP, rho_t_p) if direction < 0 else (RC, rho_t_c)
    for k in range(max_steps):
        ck, rk_r = rk
        dsing = min(float(abs(ck - RM).lower()), float(abs(ck - RP).lower()), float(abs(ck - RC).lower()), float(abs(ck).lower())) - float(rk_r.upper())
        rho = arb(min(rho_rel * dsing, 0.05))
        t, encl, new = step(rk, e, rho, N=N)
        tube.append((s, s + t, encl, step.last))
        s = s + t
        rk = new
        if float((abs(rk[0] - horizon) + rk[1]).upper()) <= rho_t * 0.999:
            return tube, (horizon, rho_t, rk, s)
    raise RuntimeError("ray did not reach the horizon disc")


def tail_lemma(horizon, rho_t, theta, direction):
    """check on the whole disc D(horizon, rho_t): Re(e^{i theta} f(r)/(r - horizon) * sgn) > 0 => monotone approach (backward
    in s for r+, forward for rc), so the remaining path stays in the disc and tends to the horizon. Uses f(r)/(r-h) as a
    polynomial quotient (no division by zero)."""
    Dd = disc(acb(horizon), arb(rho_t))
    e = acb(arb(theta).cos(), arb(theta).sin())
    # f(r) = Delta(r)/r^2, Delta = -(L/3)(r-rm)(r-rp)(r-rc)(r-r0)
    r0 = -(RM + RP + RC)
    others = [x for x in (RM, RP, RC, r0) if not (x is horizon)]
    quot = -(LAM / 3)
    for x in others:
        quot = quot * (Dd - x)
    quot = quot / (Dd * Dd)          # = f(r)/(r - horizon)
    val = (e * quot).real
    # r+: f/(r-r+) > 0 on the real axis; rc: f/(r-rc) < 0. moving away from r_ph: r+ side needs |r-r+| decreasing as s->-inf,
    # i.e. d|r-r+|^2/ds = 2|r-r+|^2 Re(e quot) > 0 ; rc side needs d|r-rc|^2/ds = 2|r-rc|^2 Re(e quot) < 0.
    return (val > 0) if direction < 0 else (val < 0), val


if __name__ == "__main__":
    import time, json, sys
    th = 3 * math.pi / 8
    for direction in (-1, +1):
        t0 = time.time()
        tube, tail = ray_tube(th, direction)
        rads = [float(b.rad().mid()) for (_, _, b, _) in tube]
        print("final state radius", tail[2][1].str(3))
        ok, val = tail_lemma(tail[0], tail[1], th, direction)
        print(f"dir={direction}: {len(tube)} steps, s_end={float(tail[3].mid()):.2f}, max ball radius {max(rads):.3e}, "
              f"min dist to rm {min(float(abs(b - RM).lower()) for (_,_,b,_) in tube):.4f}, tail lemma {ok} ({val.str(4)}), {time.time()-t0:.1f}s", flush=True)


def fpp(r):
    return -4 * M / (r * r * r) + 6 * Q2 / (r * r * r * r) - 2 * LAM / 3


def Vp(r, L):
    fr, f1, f2 = f(r), fp_c(r), fpp(r)
    return f1 * (L / (r * r) + f1 / r) + fr * (-2 * L / (r * r * r) + f2 / r - f1 / (r * r))


def V_centred(ball, L):
    """enclosure of V on an acb box via V(mid) + sup|V'| * |r - mid| (mean value on the convex box)."""
    c = acb(ball.mid())
    rad = (ball - c).abs_upper()
    dv = Vp(ball, L).abs_upper() * rad
    v = V(c, L)
    return v + acb(arb(0, dv), arb(0, dv))


def sub_balls(entry, nsub):
    """sub-enclosures of one tube step: polynomial evaluated on [t k/n, t (k+1)/n] plus the uniform error."""
    s0, s1, encl, (a, t, errw) = entry
    out = []
    for k in range(nsub):
        lo = t * k / nsub; hi = t * (k + 1) / nsub
        T = acb(arb((lo + hi).mid() / 2, ((hi - lo) / 2).upper() * 1.0000001))
        p = acb(0)
        for j in range(len(a) - 1, -1, -1):
            p = p * T + a[j]
        out.append(p + acb(arb(0, errw), arb(0, errw)))
    return out
