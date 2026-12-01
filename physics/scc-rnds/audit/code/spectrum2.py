"""Non-rigorous spectrum, part 2 (own code, high-precision Wronskian of rig.py):
 (a) purely imaginary modes: scan w = -i t, 0 < t <= 6, for sign changes of the (real) pole-removed Wronskian, refine by Newton;
 (b) photon-sphere modes n = 0, 1: Newton from the WKB guess  w ~ Omega (l+1/2) - i (n+1/2) lambda  (units kappa_-).
"""
import sys, json, os
os.environ.setdefault('AUD_PREC', '2000')
import rig
from flint import acb, arb, ctx
KP = 0.8682944606413994; KC = 5.479464285714286; OM = 8.95172089475; LAM = 2 * 2.5364154780844765
def Wpt(l, w, prec):
    ctx.prec = prec
    return rig.wronskian(acb(w.real, w.imag) if isinstance(w, complex) else w, l)
def newton(l, w0, prec, it=60):
    ctx.prec = prec
    w = acb(w0.real, w0.imag)
    for _ in range(it):
        W, Wd = rig.wronskian(acb(w.mid()), l)
        if not W.is_finite() or float(W.rad() if hasattr(W, 'rad') else 0) > 1e-6 * float(W.abs_upper()) + 1e-250: return None
        d = W / Wd
        if float(d.abs_upper()) > 2.0: d = d / float(d.abs_upper())
        w = acb((w - d).mid())
        if float(d.abs_upper()) < 1e-20:
            z = complex(float(w.real.mid()), float(w.imag.mid())); return z
    return None
def imag_scan(l, tmax=float(os.environ.get("AUD_TMAX","6.0")), dt=float(os.environ.get("AUD_DT","0.01"))):
    prec = 400
    def F(t):
        W = Wpt(l, complex(0, -t), prec)[0]
        v = float(W.real.mid())
        for n in range(1, 9): v *= (n - t / KP)
        v *= (1 - t / KC)
        return v
    roots = []; t = 0.003; prev = F(t)
    while t < tmax:
        t2 = t + dt; cur = F(t2)
        if prev * cur < 0:
            a, b, fa = t, t2, prev
            for _ in range(40):
                m = 0.5 * (a + b); fm = F(m)
                if fa * fm <= 0: b = m
                else: a, fa = m, fm
            # discard removable sign changes exactly at the poles (not zeros of W)
            m = 0.5 * (a + b)
            if min(abs(m - n * KP) for n in range(1, 9)) > 1e-6 and abs(m - KC) > 1e-6:
                z = newton(l, complex(0, -m), prec)
                roots.append(z if z is not None else complex(0, -m))
        t, prev = t2, cur
    return roots
if __name__ == '__main__':
    ls = [int(a) for a in sys.argv[1:]] or list(range(13))
    out = {}
    for l in ls:
        im = imag_scan(l)
        ps = []
        for n in (0, 1):
            g = complex(OM * (l + 0.5), -(n + 0.5) * LAM)
            z = None
            for prec in (500 + int(12 * abs(g)) + 4 * l, 900 + int(16 * abs(g)) + 8 * l):
                z = newton(l, g, prec)
                if z is not None: break
            ps.append(z)
        out[l] = dict(imag=[[z.real, z.imag] for z in im], ps=[[z.real, z.imag] if z else None for z in ps])
        print('l=%2d imaginary-axis modes (t<=6): %s' % (l, ', '.join('%.9fi' % z.imag for z in im)), flush=True)
        print('      photon-sphere n=0,1: %s   [WKB guess %.4f %.4fi]' % (', '.join(('%.9f%+.9fi' % (z.real, z.imag)) if z else 'fail' for z in ps), OM * (l + .5), -LAM / 2), flush=True)
    json.dump(out, open("spectrum2_out_%d.json" % ls[0], "w"), indent=1)
