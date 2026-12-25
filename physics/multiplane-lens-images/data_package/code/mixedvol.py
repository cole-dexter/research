# Independent recomputation of the Bernstein (BKK) root counts of the multiplane point-mass lens system
# (polynomials (13) of An, arXiv 2610.25594): normalised mixed volume by inclusion-exclusion over Minkowski sums.
import itertools, json, sys, numpy as np
from scipy.spatial import ConvexHull, QhullError

def supports(g):
    """Newton polytope vertex sets of f_1..f_K and their conjugates; variables (z1,w1,...,zK,wK)."""
    K = len(g); dim = 2 * K
    def mon(d):
        v = [0] * dim
        for k, e in d.items(): v[k] = e
        return tuple(v)
    Z = lambda k: 2 * (k - 1); W = lambda k: 2 * (k - 1) + 1
    polys = []
    for conj in (False, True):
        for k in range(1, K + 1):
            a = Z(k) if not conj else W(k); b = W(k) if not conj else Z(k)     # a: "holomorphic" variable index of plane k, b: its conjugate
            pts = set()
            nb = [k]
            if k > 1: nb.append(k - 1)
            if k < K: nb.append(k + 1)
            for e in range(g[k - 1] + 1):
                for q in nb:
                    aa = (Z(q) if not conj else W(q))
                    pts.add(mon({aa: 1, b: e}) if aa != b else None)
                if k == K: pts.add(mon({b: e}))          # source term (constant) times gbar
            for e in range(g[k - 1]):
                pts.add(mon({b: e}))
            pts.discard(None)
            polys.append(np.array(sorted(pts), float))
    # order: f1..fK, fbar1..fbarK
    return polys

def vol(points):
    pts = np.unique(points, axis=0)
    if len(pts) <= pts.shape[1]: return 0.0
    try:
        return ConvexHull(pts).volume
    except QhullError:
        return 0.0

def mixed_volume(polys):
    n = len(polys); tot = 0.0
    for r in range(1, n + 1):
        for S in itertools.combinations(range(n), r):
            pts = polys[S[0]]
            for i in S[1:]:
                pts = (pts[:, None, :] + polys[i][None, :, :]).reshape(-1, pts.shape[1])
                pts = np.unique(pts, axis=0)
            tot += (-1) ** (n - r) * vol(pts)
    return tot

if __name__ == "__main__":
    out = {}
    for g in [(1,), (2,), (3,), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (3, 1), (2, 3), (1, 4), (1, 1, 1)]:
        mv = mixed_volume(supports(g))
        if len(g) == 2: formula = (g[0] ** 2 + 1) * (g[1] ** 2 + 1) + 2 * g[0] * g[1]
        elif len(g) == 1: formula = g[0] ** 2 + 1
        else: formula = 18
        print(g, "mixed volume %.6f" % mv, "formula of An:", formula, flush=True)
        out[str(g)] = (round(mv, 6), formula)
    json.dump(out, open("mixedvol.json", "w"), indent=1)
