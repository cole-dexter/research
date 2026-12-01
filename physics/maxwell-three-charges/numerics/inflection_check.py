"""Inflection test for the caustic using the projective invariant W = det(zeta, zeta', zeta'')
along the fold curve (parametrised by polar angle about an interior point), finite differences in
double precision.  W has a double zero at each cusp (no sign change); an inflection is a sign change
of W away from cusps.  Also reports the cusp count from the reversal of zeta x zeta'."""
import numpy as np, sys
from caustic import geom
from hedgehog_check import fold_curve
def check(a, b, N=6000, guard=6):
    fc = fold_curve(a, b, N)
    if fc is None: return None
    P, multi = fc
    lam, r, _, _, _ = geom(P[:,0], P[:,1], a, b)
    z = np.stack([lam[i]*r[i]**3 for i in range(3)], 1); z /= z.sum(1)[:,None]
    z1 = (np.roll(z, -1, 0) - np.roll(z, 1, 0))/2; z2 = np.roll(z, -1, 0) - 2*z + np.roll(z, 1, 0)
    C = np.cross(z, z1)                                  # vanishes at cusps
    W = np.einsum('ij,ij->i', C, z2)                     # det(z, z', z'')
    rev = (C*np.roll(C, -1, 0)).sum(1) < 0               # C reverses through a cusp
    cus = np.where(rev)[0]
    mask = np.ones(N, bool)
    for i in cus:
        for k in range(-guard, guard+2): mask[(i+k) % N] = False
    s = np.sign(W)
    # sign changes between consecutive unmasked samples, and across each masked gap
    idx = np.where(mask)[0]; sc = int((s[idx]*s[np.roll(idx, -1)] < 0).sum())
    return len(cus), sc, multi
if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1])); M = int(sys.argv[2]); hist = {}
    lo = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-2
    for t in range(M):
        a = rng.uniform(0, 0.5); bmax = np.sqrt(1-(1-a)**2); b = bmax*np.exp(rng.uniform(np.log(lo), 0))
        r = check(a, b); key = None if r is None else (r[0], r[1], r[2] > 0)
        hist[key] = hist.get(key, 0) + 1
        if key != (3, 0, False): print("a=%.5f b=%.5f %s" % (a, b, key), flush=True)
    print(hist)
