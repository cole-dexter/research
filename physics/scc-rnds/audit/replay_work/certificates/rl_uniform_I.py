"""r19 certificate C-I (Claude): uniform in l >= 40. On the validated ray x = x_ph + s e^{i 3pi/8} (same tube as C5a):
B*sqrt2 = wR^2 - 2 wR gam - gam^2 - L (ReV0 + ImV0) - (ReV1 + ImV1),  V0 = f/r^2, V1 = f f'/r.
With S0 = sup (ReV0+ImV0), S1 = sup (ReV1+ImV1) over tube + tail discs (rigorous upper bounds), B > 0 holds for all
L >= L0 := 40*41, wR = y Omega sqrt(L), gam in [0, alpha0], as soon as
   y^2 Omega^2 - S0 - 2 y Omega alpha0 h0 - (alpha0^2 + max(S1,0)) h0^2 > 0,   h0 = L0^{-1/2}
(the left side is increasing in y for y >= alpha0 h0/Omega and the h-terms are worst at h = h0).
Outputs the smallest certified y_I (on a grid) as an exact rational."""
import math, json
from fractions import Fraction as Fr
from flint import acb, arb, ctx
import rig_ray as RR

ctx.prec = 128
TH = 3 * arb.pi() / 8          # exact angle (v2)


def V0c(ball):
    c = acb(ball.mid()); rad = (ball - c).abs_upper()
    # V0 = f/r^2 ; V0' = f'/r^2 - 2 f/r^3
    d = (RR.fp_c(ball) / (ball * ball) - 2 * RR.f(ball) / (ball * ball * ball)).abs_upper() * rad
    v = RR.f(c) / (c * c)
    return v + acb(arb(0, d), arb(0, d))


def V1c(ball):
    c = acb(ball.mid()); rad = (ball - c).abs_upper()
    # V1 = f f'/r ; V1' = f'^2/r + f f''/r - f f'/r^2
    d = (RR.fp_c(ball) ** 2 / ball + RR.f(ball) * RR.fpp(ball) / ball - RR.f(ball) * RR.fp_c(ball) / (ball * ball)).abs_upper() * rad
    v = RR.f(c) * RR.fp_c(c) / c
    return v + acb(arb(0, d), arb(0, d))


def main(NSUB=16):
    S0 = None; S1 = None
    for direction in (-1, +1):
        tube, tail = RR.ray_tube(TH, direction)
        ok, _ = RR.tail_lemma(tail[0], tail[1], TH, direction); assert ok
        balls = [b for e in tube for b in RR.sub_balls(e, NSUB)] + [RR.disc(acb(tail[0]), arb(tail[1]))]
        for b in balls:
            v0 = V0c(b); v1 = V1c(b)
            u0 = (v0.real + v0.imag).upper(); u1 = (v1.real + v1.imag).upper()
            assert u0.is_finite() and u1.is_finite(), 'non-finite sup candidate'   # v2 after K2-P7 F1
            S0 = u0 if S0 is None or u0 > S0 else S0
            S1 = u1 if S1 is None or u1 > S1 else S1
    Om2 = RR.f(acb((3 * RR.M + (9 * RR.M * RR.M - 8 * RR.Q2).sqrt()) / 2)).real / ((3 * RR.M + (9 * RR.M * RR.M - 8 * RR.Q2).sqrt()) / 2) ** 2
    Om = Om2.sqrt()
    a0 = arb(3) / 5 * RR.KM
    import os
    h0 = 1 / arb(int(os.environ.get('R19_L0', '1640'))).sqrt()
    S1p = S1 if S1 > 0 else arb(0)
    yI = None
    for k in range(900, 1400):
        y = Fr(k, 1000)
        ya = arb(y.numerator) / y.denominator
        val = ya * ya * Om2 - S0 - 2 * ya * Om * a0 * h0 - (a0 * a0 + S1p) * h0 * h0
        if val > 0:
            yI = y; break
    print("S0 = sup(ReV0+ImV0) <=", S0.str(10), " Omega^2 =", Om2.str(10), " S0/Omega^2 <=", (S0 / Om2).str(8))
    print("S1 = sup(ReV1+ImV1) <=", S1.str(10))
    print("certified y_I =", yI, "(all l >= 40, all wR >= y_I Omega sqrt(L), gam in [0, alpha0])")
    json.dump(dict(theta="3pi/8", S0=S0.str(15), S1=S1.str(15), Omega2=Om2.str(15), y_I=str(yI), L0=int(os.environ.get('R19_L0', '1640'))), open("rl_uniform_I_L%s.json" % os.environ.get('R19_L0', '1640'), "w"), indent=1)


if __name__ == "__main__":
    main()
