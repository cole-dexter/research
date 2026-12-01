"""For each shape: trace the fold curve {det M = 2/9} accurately (Newton-projected points ordered by angle
about an interior point), map to the charge simplex chart (z1,z2)/(z1+z2+z3), and report
 - number of cusps (velocity reversals), - number of inflections (sign changes of the turning between cusps),
 - total rotation of the tangent line (should be pi for a tricuspid hedgehog)."""
import numpy as np, sys
from caustic import geom, J
def fold_curve(a, b, N=4000):
    # coarse grid to find D*, centre and radius; then polar tracing by bisection along rays (D* assumed star-shaped about c; checked)
    xs = np.linspace(min(0,a), max(1,a), 500); ys = np.linspace(0, b, 500); X, Y = np.meshgrid(xs, ys)
    with np.errstate(all='ignore'): Z = J(X, Y, a, b)
    lam = geom(X, Y, a, b)[0]; ins = (lam[0]>0)&(lam[1]>0)&(lam[2]>0); Z = np.where(ins, Z, 0)
    m = Z > 2/9
    if m.sum() < 5:
        return None
    i = np.unravel_index(np.argmax(Z), Z.shape); c = np.array([X[i], Y[i]])
    for _ in range(3):   # refine centre on a local zoomed grid
        w = max(X[m].max()-X[m].min(), 1e-12); h = max(Y[m].max()-Y[m].min(), 1e-12)
        xs = np.linspace(X[m].min()-0.2*w, X[m].max()+0.2*w, 500); ys = np.linspace(max(Y[m].min()-0.2*h, 1e-15), min(Y[m].max()+0.2*h, b), 500)
        X, Y = np.meshgrid(xs, ys)
        with np.errstate(all='ignore'): Z = J(X, Y, a, b)
        lam = geom(X, Y, a, b)[0]; ins = (lam[0]>0)&(lam[1]>0)&(lam[2]>0); Z = np.where(ins, Z, 0); m = Z > 2/9
    c = np.array([X[m].mean(), Y[m].mean()])
    R = 2*np.hypot(X[m].max()-X[m].min(), Y[m].max()-Y[m].min())
    th = np.linspace(0, 2*np.pi, N, endpoint=False); dx, dy = np.cos(th), np.sin(th)
    lo = np.zeros(N); hi = np.full(N, R)
    def val(t):
        x = c[0]+t*dx; y = c[1]+t*dy
        with np.errstate(all='ignore'):
            v = J(x, y, a, b); lam = geom(x, y, a, b)[0]
        return np.where((lam[0]>0)&(lam[1]>0)&(lam[2]>0), v, 0) - 2/9
    # first exit along each ray: march then bisect
    ts = np.linspace(0, R, 400)[1:]; first = np.full(N, R); found = np.zeros(N, bool); prev = np.zeros(N)
    multi = 0
    for t in ts:
        v = val(np.full(N, t)); ex = (~found) & (v <= 0)
        first[ex] = t; lo[ex] = prev[ex]; found |= ex
        multi += int((found & (v > 0)).sum())      # re-entry => not star-shaped
        prev = np.where(found, prev, t)
    hi = first
    for _ in range(60):
        mid = 0.5*(lo+hi); v = val(mid); lo = np.where(v > 0, mid, lo); hi = np.where(v > 0, hi, mid)
    t = 0.5*(lo+hi)
    return np.stack([c[0]+t*dx, c[1]+t*dy], 1), multi
def check(a, b, N=4000):
    fc = fold_curve(a, b, N)
    if fc is None: return None
    P, multi = fc
    lam, r, _, _, _ = geom(P[:,0], P[:,1], a, b)
    z = np.stack([lam[i]*r[i]**3 for i in range(3)], 1); z /= z.sum(1)[:,None]
    w = z[:, :2]
    v = np.roll(w, -1, 0) - w; sp = np.hypot(v[:,0], v[:,1]); d = v/sp[:,None]
    cr = d[:,0]*np.roll(d[:,1], -1) - d[:,1]*np.roll(d[:,0], -1); dt = (d*np.roll(d, -1, 0)).sum(1)
    cusp = dt < -0.3
    turn = np.arctan2(cr, dt)                       # signed turning at each vertex (cusps give ~ +-pi)
    line_turn = np.where(cusp, turn - np.sign(turn)*np.pi, turn)   # turning of the tangent LINE
    s = np.sign(line_turn[np.abs(line_turn) > 1e-9])
    infl = int((s*np.roll(s, -1) < 0).sum())
    return int(cusp.sum()), infl, line_turn.sum()/np.pi, multi
if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1])); M = int(sys.argv[2]); hist = {}
    for t in range(M):
        a = rng.uniform(0, 0.5); bmax = np.sqrt(1-(1-a)**2); b = bmax*np.exp(rng.uniform(np.log(1e-2), 0))
        r = check(a, b)
        if r is None: key = None
        else: key = (r[0], r[1], round(abs(r[2]), 3), r[3] > 0)
        hist[key] = hist.get(key, 0) + 1
        if key != (3, 0, 1.0, False): print("a=%.5f b=%.5f %s" % (a, b, key), flush=True)
    print(hist)
