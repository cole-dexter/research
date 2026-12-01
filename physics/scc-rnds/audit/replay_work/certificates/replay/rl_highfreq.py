"""r19 certificate C5a (Claude, phase 3): for l = 0..LMAX-1 and all w = wR - i gam with wR >= R_l (the LD cover bound) and
0 <= gam <= alpha0 = 3/5 k-, W_l(w) != 0, by lemma RL on the validated ray x = x_ph + s e^{i 3pi/8} (theta' = 0, g = 0).
B(r) = cos2t (ReV - wR^2 + gam^2) - sin2t (ImV + 2 wR gam).  With t = 3pi/8: cos2t = -1/sqrt2, sin2t = 1/sqrt2, so
B = (wR^2 - 2 wR gam - gam^2 - ReV - ImV)/sqrt2: increasing in wR for wR >= gam, concave in gam -> check wR = R_l, gam in {0, alpha0}.
End condition wR sin t > gam cos t holds since R_l > gam.
Every tube ball (sub-divided in tau) and both tail discs are checked by ball arithmetic.
"""
import math, json, sys, time
from fractions import Fraction as Fr
from flint import acb, arb, ctx
import rig_ray as RR
import ld_run as LDR

ctx.prec = 128
TH = 3 * arb.pi() / 8          # exact angle (v2; v1 used the float 3*math.pi/8)
ALPHA0 = arb(3) / 5 * RR.KM
NSUB = 16


def B_lower(rball, L, wR, gam):
    Vv = RR.V_centred(rball, L)
    val = (wR * wR - 2 * wR * gam - gam * gam - Vv.real - Vv.imag) / arb(2).sqrt()
    return val


def main(LMAX=40):
    tubes = {}
    for direction in (-1, +1):
        tube, tail = RR.ray_tube(TH, direction)
        ok, val = RR.tail_lemma(tail[0], tail[1], TH, direction)
        assert ok, "tail lemma failed"
        tubes[direction] = (tube, tail)
    out = []
    for ell in range(LMAX):
        L = ell * (ell + 1)
        Rk = LDR.R_cover(ell)
        wR = arb(Rk.numerator) / Rk.denominator * RR.KM
        worst = None
        for gam in (arb(0), ALPHA0):
            for direction in (-1, +1):
                tube, tail = tubes[direction]
                for entry in tube:
                    for ball in RR.sub_balls(entry, NSUB):
                        b = B_lower(ball, L, wR, gam)
                        assert b.is_finite(), 'non-finite B'   # v2 after K2-P7 F1
                        if worst is None or b.lower() < worst.lower():
                            worst = b
                hz, rt = tail[0], tail[1]
                Dd = RR.disc(acb(hz), arb(rt))
                b = B_lower(Dd, L, wR, gam)
                assert b.is_finite(), 'non-finite B'
                if b.lower() < worst.lower():
                    worst = b
        ok = bool(worst > 0)
        out.append(dict(ell=ell, R_over_km=str(Rk), min_B=worst.str(6), pass_=ok))
        print(f"l={ell:2d} R={float(Rk):7.2f} k-: min B lower bound over tube+tails, gam in {{0,alpha0}}: {worst.str(6)}  pass={ok}", flush=True)
    json.dump(dict(theta="3pi/8", prec=ctx.prec, rows=out, steps={d: len(tubes[d][0]) for d in tubes}), open("rl_highfreq.json", "w"), indent=1)
    print("ALL PASS" if all(r["pass_"] for r in out) else "SOME FAIL")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 40)
