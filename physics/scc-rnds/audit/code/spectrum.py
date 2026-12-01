"""Non-rigorous independent spectrum: Chebyshev collocation QEP (double) -> candidates; Newton refinement with the
high-precision Frobenius/Taylor Wronskian of rig.py (independent of the collocation). Units: w = omega/kappa_-."""
import sys, json, os
import numpy as np, scipy.linalg as sl
from fractions import Fraction as Fr
os.environ.setdefault('AUD_PREC', '1400')
import rig
from flint import acb, arb, ctx
P = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'polys.json')))
def pol(name): return np.array([float(Fr(s)) for s in P[name]])  # ascending
from numpy.polynomial import polynomial as Pn
Delta, T1, U, qt = pol('Delta'), pol('T1'), pol('U'), pol('qt')
A = Pn.polymul(Delta, qt); B0 = Pn.polymul(Pn.polyder(Delta), qt); B1 = Pn.polymul(T1, qt); C2 = U; C1 = Pn.polymul(Pn.polyder(T1), qt); C0 = qt
def cheb(N):
    x = np.cos(np.pi * np.arange(N + 1) / N); c = np.hstack([2, np.ones(N - 1), 2]) * (-1) ** np.arange(N + 1)
    X = np.tile(x, (N + 1, 1)).T; dX = X - X.T
    D = np.outer(c, 1 / c) / (dX + np.eye(N + 1)); D -= np.diag(D.sum(axis=1)); return D, x
def candidates(l, N):
    D, x = cheb(N); r = 1.5 + 0.5 * x; D = 2 * D; D2 = D @ D
    ev = lambda p: Pn.polyval(r, p)
    L = l * (l + 1)
    M0 = np.diag(ev(A)) @ D2 + np.diag(ev(B0)) @ D - L * np.diag(ev(C0))
    M1 = -2j * np.diag(ev(B1)) @ D - 1j * np.diag(ev(C1))
    M2 = np.diag(ev(C2)).astype(complex)
    n = N + 1; Z = np.zeros((n, n)); I = np.eye(n)
    Aa = np.block([[Z, I], [-M0, -M1]]); Bb = np.block([[I, Z], [Z, M2]])
    w = sl.eigvals(Aa, Bb); return w[np.isfinite(w)]
def newton(l, w0, it=40):
    ctx.prec = 300 + int(7 * abs(w0))
    w = acb(complex(w0).real, complex(w0).imag)
    for _ in range(it):
        W, Wd = rig.wronskian(acb(w.mid()), l)
        if not (W.real.rad() < 1e-3 * abs(float(W.abs_upper())) + 1e-300): return None
        d = W / Wd; w = acb((w - d).mid())
        if float(d.abs_upper()) < 1e-25: return complex(w), float((W / Wd).abs_upper())
    return None
if __name__ == '__main__':
    ls = [int(a) for a in sys.argv[1:]] or list(range(13))
    out = {}
    for l in ls:
        c1 = candidates(l, 100); c2 = candidates(l, 130)
        cand = [w for w in c1 if w.real > -1e-6 and w.imag > -3.2 and abs(w) < 140 and np.min(np.abs(c2 - w)) < 3e-2 * (1 + abs(w))]
        cand.sort(key=lambda z: -z.imag)
        res = []
        for w in cand:
            r = newton(l, w)
            if r is None: res.append(dict(cand=[w.real, w.imag], refined=None)); continue
            z = r[0]
            if any(abs(z - complex(*q['refined'])) < 1e-12 for q in res if q['refined']): continue
            res.append(dict(cand=[w.real, w.imag], refined=[z.real, z.imag]))
        out[l] = res
        print('l=%d' % l, flush=True)
        for q in res:
            print('   cand %+.6f %+.6fi   refined %s' % (q['cand'][0], q['cand'][1], ('%+.12f %+.12fi' % tuple(q['refined'])) if q['refined'] else 'Newton failed'), flush=True)
    json.dump(out, open('spectrum_out.json', 'w'), indent=1)
