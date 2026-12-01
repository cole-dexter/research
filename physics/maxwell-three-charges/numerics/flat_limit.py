"""Universal flat-triangle limit.  When the triangle degenerates (b -> 0) the four-equilibria regime
survives only when charges 1,2 are balanced so that their saddle point sits under p3 and
zeta_3 = O(b^3).  After rescaling, the problem becomes: a unit point charge at the origin in the
quadratic saddle potential of the two far charges,
    F_c(x, y) = (x - c1)^2 - (y - c2)^2 / 2 + 1/r,          (y < 0 is the triangle side)
with equilibrium map  Phi0(x, y) = ( x (1 - 1/(2 r^3)),  y (1 + 1/r^3) ) = c.
Check numerically: region of minima D0 = {Hess F > 0} in y<0, fold curve, cusps, inflections,
and number of preimages."""
import numpy as np, contourpy
def hess(x, y):
    r2 = x*x+y*y; r = np.sqrt(r2); r3 = r*r2
    hxx = 2 + (3*x*x/r2 - 1)/r3; hyy = -1 + (3*y*y/r2 - 1)/r3; hxy = 3*x*y/(r2*r3)
    return hxx, hxy, hyy
def phi(x, y):
    r3 = (x*x+y*y)**1.5
    return x*(1 - 0.5/r3), y*(1 + 1/r3)
xs = np.linspace(-1.5, 1.5, 3001); ys = np.linspace(-2.0, -1e-3, 3001); X, Y = np.meshgrid(xs, ys)
hxx, hxy, hyy = hess(X, Y); det = hxx*hyy - hxy**2
D = (det > 0) & (hxx + hyy > 0)
print("D0 bbox x:[%.4f,%.4f] y:[%.4f,%.4f] area %.5f" % (X[D].min(), X[D].max(), Y[D].min(), Y[D].max(), D.mean()*3*2))
lines = [l for l in contourpy.contour_generator(xs, ys, det).lines(0.0) if len(l) > 100]
print("fold components in y<0:", len(lines), [len(l) for l in lines])
for line in lines:
    # refine by polar tracing about centroid
    c = line.mean(0); N = 20000; th = np.linspace(0, 2*np.pi, N, endpoint=False)
    lo = np.zeros(N); hi = np.full(N, 3.0)
    f = lambda t: (lambda h: h[0]*h[2]-h[1]**2)(hess(c[0]+t*np.cos(th), c[1]+t*np.sin(th)))
    # first sign change along the ray
    ts = np.linspace(0, 1.5, 3000)[1:]; first = np.full(N, np.nan); prev = np.zeros(N); found = np.zeros(N, bool)
    for t in ts:
        v = f(t); ex = (~found) & (v <= 0); first[ex] = t; lo[ex] = prev[ex]; found |= ex; prev = np.where(found, prev, t)
    hi = first
    for _ in range(60):
        mid = 0.5*(lo+hi); v = f(mid); lo = np.where(v > 0, mid, lo); hi = np.where(v > 0, hi, mid)
    t = 0.5*(lo+hi); x = c[0]+t*np.cos(th); y = c[1]+t*np.sin(th)
    w = np.stack(phi(x, y), 1)
    w1 = (np.roll(w, -1, 0)-np.roll(w, 1, 0))/2; w2 = np.roll(w, -1, 0)-2*w+np.roll(w, 1, 0)
    rev = (w1*np.roll(w1, -1, 0)).sum(1) < 0; cus = np.where(rev)[0]
    k = w1[:,0]*w2[:,1]-w1[:,1]*w2[:,0]
    mask = np.ones(N, bool)
    for i in cus:
        for j in range(-8, 10): mask[(i+j) % N] = False
    idx = np.where(mask)[0]; s = np.sign(k[idx]); infl = int((s*np.roll(s, -1) < 0).sum())
    print("centroid", c.round(4), "cusps", len(cus), "at xy", [(round(x[i],4), round(y[i],4)) for i in cus], "c:", [tuple(w[i].round(4)) for i in cus], "inflections", infl, "ymax on fold %.5f" % y.max())
# preimage counts for random c near the caustic
import numba as nb
rng = np.random.default_rng(0); cnts = {}
for trial in range(4000):
    c1, c2 = rng.uniform(-1.2, 1.2), rng.uniform(-3.0, 0.5)
    sols = []
    for x0 in np.linspace(-2, 2, 15):
        for y0 in np.linspace(-3, -0.02, 22):
            x, y = x0, y0; ok = False
            for it in range(60):
                p = phi(x, y); gx, gy = p[0]-c1, p[1]-c2
                # gradient of F_c is (2 gx, -gy); Newton on grad
                hxx, hxy, hyy = hess(x, y); d = hxx*hyy-hxy*hxy
                if d == 0: break
                Gx, Gy = 2*gx, -gy
                sx = (hyy*Gx-hxy*Gy)/d; sy = (hxx*Gy-hxy*Gx)/d
                st = np.hypot(sx, sy); lim = 0.3*np.hypot(x, y)
                if st > lim: sx *= lim/st; sy *= lim/st
                x -= sx; y -= sy
                if st < 1e-13: ok = True; break
            if ok and y < 0 and not any(abs(x-a)+abs(y-b) < 1e-8 for a, b, _ in sols):
                hxx, hxy, hyy = hess(x, y); sols.append((x, y, hxx*hyy-hxy*hxy > 0))
    key = (len(sols), sum(1 for s in sols if s[2])); cnts[key] = cnts.get(key, 0) + 1
print("(#equilibria in y<0, #minima) histogram:", cnts)
