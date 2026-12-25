# Second, independent program: recount the images of a rational lens without any code from lens.py / exact.py.
# Stage 1: plain complex Newton iteration (numpy doubles) from many starting points (a grid, plus clouds around every
#          mass and every obstruction point).  Stage 2: every distinct limit point is refined with mpmath at 50 digits,
#          the residual, the Jacobian determinant (parity, magnification) and the mutual distances are printed.
#   python verify50.py lens.json
import sys, json
pass   # mpmath lives here on this machine
from fractions import Fraction as Fr
import numpy as np
import mpmath as mp
mp.mp.dps = 50

d = json.load(open(sys.argv[1]))
K = len(d["m"])
masses = [[Fr(v) for v in mm] for mm in d["m"]]
pos = [[(Fr(a), Fr(b)) for a, b in pp] for pp in d["p"]]
ysrc = (Fr(d["y"][0]), Fr(d["y"][1]))
if K == 1: beta = {}
elif K == 2: beta = {(0, 1): Fr(d["beta"])}
else:
    t = [Fr(v) for v in d["t"]]
    beta = {(j, k): (t[k] - t[j]) / (t[k] * (1 - t[j])) for j in range(K) for k in range(j + 1, K)}

def lens_map(x, num):
    """returns f = eta(x) - y, and the plane positions; num = numpy (float) or mpmath"""
    if num == "np":
        cv = lambda q: complex(float(q[0]), float(q[1])); rv = float; conj = np.conj
    else:
        cv = lambda q: mp.mpc(mp.mpf(q[0].numerator) / q[0].denominator, mp.mpf(q[1].numerator) / q[1].denominator)
        rv = lambda q: mp.mpf(q.numerator) / q.denominator; conj = mp.conj
    a = []; xs = []
    for k in range(K):
        xk = x
        for j in range(k):
            xk = xk - rv(beta[(j, k)]) * a[j]
        R = 0
        for m, p in zip(masses[k], pos[k]):
            R = R + rv(m) / (xk - cv(p))
        a.append(conj(R)); xs.append(xk)
    f = x - cv(ysrc)
    for k in range(K): f = f - a[k]
    return f, xs

def newton_np(x, it=80, h=1e-7):
    x = np.array(x, complex)
    with np.errstate(all="ignore"):
        for _ in range(it):
            f = lens_map(x, "np")[0]
            fx = (lens_map(x + h, "np")[0] - f) / h; fy = (lens_map(x + 1j * h, "np")[0] - f) / h
            det = fx.real * fy.imag - fx.imag * fy.real
            dx = (f.real * fy.imag - f.imag * fy.real) / det; dy = (fx.real * f.imag - fx.imag * f.real) / det
            step = dx + 1j * dy
            bad = ~np.isfinite(step); step[bad] = 0
            x = x - step
    return x

rng = np.random.default_rng(12345)
allp = [complex(float(a), float(b)) for pp in pos for a, b in pp]
R0 = 3 + max(abs(q) for q in allp) + abs(complex(float(ysrc[0]), float(ysrc[1])))
gx = np.linspace(-R0, R0, 161)
starts = list((gx[:, None] + 1j * gx[None, :]).ravel())
for q in allp:
    for s in (1.0, 0.3, 0.1, 0.03, 0.01, 1e-3):
        starts += list(q + s * (rng.normal(size=1500) + 1j * rng.normal(size=1500)))
x = newton_np(starts)
with np.errstate(all="ignore"):
    res = np.abs(lens_map(x, "np")[0])
x = x[np.isfinite(res) & (res < 1e-10)]
uniq = []
for v in x:
    if all(abs(v - u) > 1e-7 for u in uniq): uniq.append(v)
print("stage 1: %d starting points, %d distinct limit points" % (len(starts), len(uniq)))

def refine(v):
    z = mp.mpc(v.real, v.imag)
    for _ in range(12):
        h = mp.mpf(10) ** (-25)
        f = lens_map(z, "mp")[0]
        fx = (lens_map(z + h, "mp")[0] - lens_map(z - h, "mp")[0]) / (2 * h)
        fy = (lens_map(z + 1j * h, "mp")[0] - lens_map(z - 1j * h, "mp")[0]) / (2 * h)
        det = fx.real * fy.imag - fx.imag * fy.real
        z = z - mp.mpc((f.real * fy.imag - f.imag * fy.real) / det, (fx.real * f.imag - fx.imag * f.real) / det)
    f = lens_map(z, "mp")[0]
    return z, abs(f), det

out = []
for v in uniq:
    z, r, det = refine(v)
    out.append((z, r, det))
out.sort(key=lambda o: (float(o[0].real), float(o[0].imag)))
ok = 0; summu = mp.mpf(0)
print(" #        Re x                 Im x            |residual|     det J       magnification")
for i, (z, r, det) in enumerate(out):
    good = r < mp.mpf(10) ** (-40)
    ok += good; summu += 1 / det
    print("%2d  %20s %20s   %8s  %12s  %10s %s" % (i + 1, mp.nstr(z.real, 15), mp.nstr(z.imag, 15), mp.nstr(r, 2), mp.nstr(det, 8), mp.nstr(1 / det, 6), "" if good else "NOT CONVERGED"))
dmin = min(abs(out[i][0] - out[j][0]) for i in range(len(out)) for j in range(i)) if len(out) > 1 else 0
npos = sum(1 for o in out if o[2] > 0); nneg = sum(1 for o in out if o[2] < 0)
print("images with residual < 1e-40 at 50 digits: %d ; positive parity %d, negative parity %d ; smallest mutual distance %s ; smallest |det| %s"
      % (ok, npos, nneg, mp.nstr(dmin, 5), mp.nstr(min(abs(o[2]) for o in out), 5)))
print("sum of signed magnifications %s ; total magnification %s" % (mp.nstr(summu, 12), mp.nstr(sum(abs(1 / o[2]) for o in out), 8)))
