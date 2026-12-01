"""Self-test of the validated integrator against an analytic invariant:
x(r) = sum_i log(r - r_i)/f'(r_i)  satisfies  x(r(sigma)) - x(r_P) = sgn * int_0^sigma exp(i theta).
The increment of x is accumulated along the computed ball chain (principal logs of ratios of
consecutive points, which are close to 1), and compared with the exact right-hand side."""
from core import *
from scipy.integrate import quad
import math, cmath

ctx.prec = PREC_INT
c = consts()
roots = [RM, RP, RC, R0]


def fpr(x):          # exact f'(r_i) = N'(r_i)/r_i^2
    N = -LAM3
    p = Q_(1)
    for y in roots:
        if y != x:
            p *= (x - y)
    return N * p / (x * x)


def dx_chain(steps, nsub=8):
    tot = acb(0)
    prev = None
    for st in steps:
        for j in range(nsub + 1):
            r = st.eval(st.h * j / nsub)
            if prev is not None:
                for ri in roots:
                    tot += ((r - acb(A(ri))) / (prev - acb(A(ri)))).log() / A(fpr(ri))
            prev = r
    return tot


th = 3 * arb.pi() / 8
prof = Profile([(0.0, None, const_piece(th))])
for sgn, hc, tr in ((-1, RP, Q_(1, 100)), (1, RC, Q_(1, 50))):
    steps, sig, r = integrate(prof, sgn, c['rP'], lambda s, r: in_disc(r, hc, tr))
    lhs = dx_chain(steps)
    rhs = sgn * (acb(0, 1) * acb(th)).exp() * arb(sig)
    d = lhs - rhs
    print('ray 3pi/8 sgn %+d: sigma_end=%.6f  |x-increment - sgn e^{i th} sigma| <= %.3e  contains0=%s'
          % (sgn, sig, float(abs(d).upper()), d.contains(0)))

from cert_modeC import load_params, HalfPath
for side, k in (('L', 48), ('R', 28), ('L', 10)):
    sd, ramp, thi, rho_t = load_params(side)[k]
    hp = HalfPath(side, sd, ramp, thi, rho_t)
    ctx.prec = PREC_INT
    lhs = dx_chain(hp.steps)
    sb = sd + ramp
    thf = lambda s: 0.0 if s <= sd else (thi if s >= sb else thi * (3 * ((s - sd) / (sb - sd)) ** 2 - 2 * ((s - sd) / (sb - sd)) ** 3))
    re = quad(lambda s: math.cos(thf(s)), sd, sb, epsabs=1e-13, epsrel=1e-13)[0]
    im = quad(lambda s: math.sin(thf(s)), sd, sb, epsabs=1e-13, epsrel=1e-13)[0]
    tot = sd + (re + 1j * im) + cmath.exp(1j * thi) * (hp.sig_end - sb)
    tot *= hp.sgn
    l = complex(float(lhs.real.mid()), float(lhs.imag.mid()))
    print('mode C %s cell %d: sigma_end=%.4f  x-increment (validated chain) = %r ; quadrature of e^{i theta} = %r ; diff %.2e'
          % (side, k, hp.sig_end, l, tot, abs(l - tot)))
