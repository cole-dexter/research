"""Explore D = {x in plane : det Hess V(x) > 0} for Coulomb (alpha=1/2) three charges.
In the plane tr Hess V = sum zeta_i r_i^-3 > 0, so D is exactly where V is locally strictly convex,
and every local minimum lies in D.  If D is convex then V has at most one critical point in D,
hence at most one minimum, hence at most 4 equilibria.  Test: is D connected / convex?"""
import numpy as np, sys
from scipy import ndimage
from scipy.spatial import ConvexHull
def detH(X, Y, a, b, z, al=0.5):
    P = [(0,0),(1,0),(a,b)]
    hxx = hxy = hyy = 0
    for (px,py), zi in zip(P, z):
        dx = X-px; dy = Y-py; r = dx*dx+dy*dy
        w = zi*r**(-al-1); w2 = -2*(al+1)*zi*r**(-al-2)
        hxx = hxx + w + w2*dx*dx; hyy = hyy + w + w2*dy*dy; hxy = hxy + w2*dx*dy
    return hxx*hyy-hxy*hxy
rng = np.random.default_rng(int(sys.argv[1])); M = int(sys.argv[2]); n = 500
worst = []
ncomp = {}
for t in range(M):
    a = rng.uniform(-1, 2); b = np.exp(rng.uniform(np.log(0.03), np.log(3)))
    z = [10**rng.uniform(-2,2), 10**rng.uniform(-2,2), 1.0]
    xs = np.linspace(min(0,a), max(1,a), n); ys = np.linspace(0, b, n)
    X, Y = np.meshgrid(xs, ys)
    with np.errstate(all='ignore'):
        D = detH(X, Y, a, b, z) > 0
    U = Y/b; W = X-U*a; D &= (U>0)&(W>0)&(U+W<1)
    lab, k = ndimage.label(D)
    # ignore components touching the frame (det may be positive far away? check) and tiny ones
    comps = []
    for c in range(1, k+1):
        m = lab == c
        if m.sum() < 30: continue
        frame = m[0].any() or m[-1].any() or m[:,0].any() or m[:,-1].any()
        comps.append((m.sum(), frame, c))
    ncomp[len(comps)] = ncomp.get(len(comps), 0) + 1
    for area, frame, c in comps:
        m = lab == c
        pts = np.stack([X[m], Y[m]], 1)
        try:
            h = ConvexHull(pts); cell = (xs[1]-xs[0])*(ys[1]-ys[0])
            ratio = area*cell/h.volume
        except Exception: ratio = np.nan
        worst.append((ratio, len(comps), frame, a, b, z[0], z[1]))
worst.sort(key=lambda r: r[0])
print("components histogram", ncomp)
for w in worst[:12]: print("ratio %.4f ncomp %d frame %s a=%.4f b=%.4f z1=%.4g z2=%.4g" % w)
