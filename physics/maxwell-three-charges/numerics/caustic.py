"""Fold curve dD* = {det M = 2/9} and its image (caustic) under Phi, per triangle shape.
Counts components of D*, and cusps on each fold component (zeros of k . grad J along the curve,
k = kernel of H = 3M - I, J = det M)."""
import numpy as np, contourpy, sys
def geom(X, Y, a, b):
    l3 = Y/b; l2 = X - l3*a; l1 = 1 - l2 - l3
    d = [(X, Y), (X-1, Y), (X-a, Y-b)]
    r = [np.hypot(dx, dy) for dx, dy in d]
    u = [(dx/ri, dy/ri) for (dx, dy), ri in zip(d, r)]
    lam = [l1, l2, l3]
    mxx = sum(l*ux*ux for l, (ux, uy) in zip(lam, u)); mxy = sum(l*ux*uy for l, (ux, uy) in zip(lam, u)); myy = sum(l*uy*uy for l, (ux, uy) in zip(lam, u))
    return lam, r, mxx, mxy, myy
def J(X, Y, a, b):
    lam, r, mxx, mxy, myy = geom(X, Y, a, b); return mxx*myy - mxy*mxy
def analyse(a, b, n=700):
    xs = np.linspace(min(0, a), max(1, a), n); ys = np.linspace(0, b, n)
    X, Y = np.meshgrid(xs, ys)
    with np.errstate(all='ignore'):
        Z = J(X, Y, a, b)
    lam, _, _, _, _ = geom(X, Y, a, b)
    inside = (lam[0] > 0) & (lam[1] > 0) & (lam[2] > 0)
    Z = np.where(inside, Z, 0.0)
    cg = contourpy.contour_generator(xs, ys, Z)
    comps = []
    for line in cg.lines(2/9):
        if len(line) < 20: continue
        closed = np.allclose(line[0], line[-1])
        x, y = line[:,0], line[:,1]
        h = 1e-6*max(1, b)
        gx = (J(x+h, y, a, b) - J(x-h, y, a, b))/(2*h); gy = (J(x, y+h, a, b) - J(x, y-h, a, b))/(2*h)
        lam, r, mxx, mxy, myy = geom(x, y, a, b)
        # kernel of 3M - I : eigenvector of M with eigenvalue 1/3
        kx = mxy; ky = 1/3 - mxx
        alt = np.abs(kx) + np.abs(ky) < 1e-9
        kx = np.where(alt, 1/3 - myy, kx); ky = np.where(alt, mxy, ky)
        nk = np.hypot(kx, ky); kx /= nk; ky /= nk
        for i in range(1, len(kx)):            # make k continuous along the curve
            if kx[i]*kx[i-1] + ky[i]*ky[i-1] < 0: kx[i:] *= -1; ky[i:] *= -1; 
        q = kx*gx + ky*gy
        s = np.sign(q); cusps = int((s[1:]*s[:-1] < 0).sum())
        if closed and kx[0]*kx[-1] + ky[0]*ky[-1] < 0: cusps += 1   # k flips sign once around (Mobius): one extra sign change hidden at the seam
        z = np.stack([lam[i]*r[i]**3 for i in range(3)], 1); z /= z.sum(1)[:,None]
        comps.append(dict(closed=bool(closed), npts=len(line), cusps=cusps, zeta=z, xy=line))
    return comps
if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1])); M = int(sys.argv[2]); hist = {}
    for t in range(M):
        a = rng.uniform(0, 0.5); bmax = np.sqrt(1-(1-a)**2); b = bmax*np.exp(rng.uniform(np.log(3e-3), 0))
        c = analyse(a, b)
        key = tuple(sorted((k['closed'], k['cusps']) for k in c))
        hist[key] = hist.get(key, 0) + 1
        if key != ((True, 3),): print("a=%.5f b=%.5f %s" % (a, b, key), flush=True)
    print(hist)
