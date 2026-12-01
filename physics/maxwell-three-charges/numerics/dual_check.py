"""Check conditions (B1), (B2) of notes/strategy.md through the dual description:
tangent line of the caustic at Phi(x), x on the fold curve, is L_i = cos(phi_i - psi)/r_i^2 with
e^{2 i psi} = -m/|m|.  Charges are rescaled by zeta_c = Phi(centre) so that flat shapes stay well
conditioned; l = (1,1,1) in the rescaled chart.
 N(s) = det(L, L', l) must not vanish; cusp function q(s) = angle between fold tangent and k must
 have exactly 3 sign changes (mod pi)."""
import numpy as np, sys
from hedgehog_check import fold_curve
def check(a, b, N=4000):
    fc = fold_curve(a, b, N)
    if fc is None: return None
    P, multi = fc
    px = np.array([0, 1, a]); py = np.array([0, 0, b])
    dx = P[:,0,None]-px; dy = P[:,1,None]-py; r = np.hypot(dx, dy); ph = np.arctan2(dy, dx)
    l3 = P[:,1]/b; l2 = P[:,0]-l3*a; lam = np.stack([1-l2-l3, l2, l3], 1)
    m = (lam*np.exp(2j*ph)).sum(1)
    psi = 0.5*np.angle(-m)
    psi = np.unwrap(2*psi)/2                                # continuous kernel angle along the curve
    c = P.mean(0); dc = c[None,:]-np.stack([px, py], 1); rc = np.hypot(dc[:,0], dc[:,1])
    lc3 = c[1]/b; lc2 = c[0]-lc3*a; zc = np.array([1-lc2-lc3, lc2, lc3])*rc**3
    L = np.cos(ph-psi[:,None])/r**2*zc[None,:]
    L /= np.abs(L).max(1)[:,None]
    L1 = (np.roll(L, -1, 0)-np.roll(L, 1, 0))/2
    # psi is continuous but may change by pi around the loop -> L flips sign at the seam; fix the two seam rows
    if np.dot(L[0], L[-1]) < 0:
        L1[0] = (L[1]+L[-1])/2; L1[-1] = (-L[0]-L[-2])/2
    Nv = np.einsum('ij,ij->i', np.cross(L, L1), np.ones((len(L), 3)))
    tx = np.roll(P[:,0], -1)-np.roll(P[:,0], 1); ty = np.roll(P[:,1], -1)-np.roll(P[:,1], 1)
    q = np.sin(np.arctan2(ty, tx)-psi)                      # zero iff tangent parallel to k
    sq = np.sign(q); cus = int((sq*np.roll(sq, -1) < 0).sum())
    if np.dot(np.cos(ph[0]-psi[0]), np.cos(ph[-1]-psi[-1])) < 0: cus += 0
    rel = np.abs(Nv).min()/np.abs(Nv).max()
    return cus, int(np.sign(Nv).min()), int(np.sign(Nv).max()), rel, (psi[-1]-psi[0])/np.pi
if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1])); M = int(sys.argv[2]); lo = float(sys.argv[3]); hist = {}; worst = 1
    for t in range(M):
        a = rng.uniform(0, 0.5); bmax = np.sqrt(1-(1-a)**2); b = bmax*np.exp(rng.uniform(np.log(lo), 0))
        r = check(a, b)
        key = None if r is None else (r[0], r[1], r[2])
        hist[key] = hist.get(key, 0) + 1
        if r is not None: worst = min(worst, r[3])
        if key not in ((3, 1, 1), (3, -1, -1), (2, 1, 1), (2, -1, -1)): print("a=%.5f b=%.6f %s" % (a, b, r), flush=True)
    print(hist, "min |N|/max|N| over all shapes: %.4f" % worst)
