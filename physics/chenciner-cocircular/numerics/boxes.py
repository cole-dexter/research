"""Prototype of the box-covering proof for n bodies (float intervals, not yet rigorous rounding).
Coordinates: gaps g_1..g_{n-1} (box), g_n = 2 pi - sum.  Arc from body i to body j (i<j): phi = g_i + ... + g_{j-1},
computed as a sum of box gaps, or as 2 pi minus the complementary arc when the arc contains g_n (never: i<j arcs avoid g_n).
R_ij = 1/(4 sin(phi/2)),  T_ij = cos(phi/2)/(4 sin^2(phi/2)) for i<j, T_ji = -T_ij.
Certificate (y, z), sum z = 0:  w_j = sum_i (R_ji z_i - T_ji y_i) > 0 for all j on the whole box."""
import numpy as np, sys, time
from scipy.optimize import linprog
TWO_PI = 2*np.pi
def fR(lo, hi):                      # 1/(4 sin(phi/2)) on [lo,hi] subset (0, 2pi): convex, minimum at pi
    a = 1/(4*np.sin(lo/2)) if lo > 0 else np.inf; b = 1/(4*np.sin(hi/2)) if hi < TWO_PI else np.inf
    mn = 0.25 if lo <= np.pi <= hi else min(a, b)
    return mn, max(a, b)
def fT(lo, hi):                      # cos(phi/2)/(4 sin^2(phi/2)): decreasing on (0, 2pi)
    a = np.cos(lo/2)/(4*np.sin(lo/2)**2) if lo > 0 else np.inf; b = np.cos(hi/2)/(4*np.sin(hi/2)**2) if hi < TWO_PI else -np.inf
    return b, a
def interval_matrices(glo, ghi):
    n = len(glo)+1; Rl = np.zeros((n, n)); Ru = np.zeros((n, n)); Tl = np.zeros((n, n)); Tu = np.zeros((n, n))
    cl = np.r_[0, np.cumsum(glo)]; cu = np.r_[0, np.cumsum(ghi)]
    for i in range(n):
        for j in range(i+1, n):
            lo = cl[j]-cl[i]; hi = min(cu[j]-cu[i], TWO_PI)        # arc i -> j uses gaps i..j-1 (all box coordinates)
            a, b = fR(lo, hi); Rl[i, j] = Rl[j, i] = a; Ru[i, j] = Ru[j, i] = b
            a, b = fT(lo, hi); Tl[i, j] = a; Tu[i, j] = b; Tl[j, i] = -b; Tu[j, i] = -a
    return Rl, Ru, Tl, Tu
def w_lower(glo, ghi, y, z):
    Rl, Ru, Tl, Tu = interval_matrices(glo, ghi)
    with np.errstate(invalid='ignore'):
        a = np.where(z[None, :] >= 0, Rl*z[None, :], Ru*z[None, :])          # lower bound of R_ji z_i
        b = np.where(y[None, :] >= 0, -Tu*y[None, :], -Tl*y[None, :])        # lower bound of -T_ji y_i
    a = np.nan_to_num(a, nan=0.0, posinf=np.inf, neginf=-np.inf); b = np.nan_to_num(b, nan=0.0, posinf=np.inf, neginf=-np.inf)
    np.fill_diagonal(a, 0); np.fill_diagonal(b, 0)
    return (a+b).sum(1)
def certificate(g):
    n = len(g)+1; th = np.r_[0, np.cumsum(g)]
    ph = th[None, :]-th[:, None]; s = np.sin(ph/2); np.fill_diagonal(s, 1.0)
    R = 1/(4*np.abs(s)); T = np.cos(ph/2)/(4*s*np.abs(s)); np.fill_diagonal(R, 0); np.fill_diagonal(T, 0)
    cs = np.abs(R).sum(0)+np.abs(T).sum(0)
    A = np.hstack([T, -R, cs[:, None]])
    res = linprog(c=np.r_[np.zeros(2*n), -1.0], A_ub=A, b_ub=np.zeros(n), A_eq=np.r_[np.zeros(n), np.ones(n), 0.0][None, :], b_eq=[0.0],
                  bounds=[(-1, 1)]*(2*n)+[(None, None)], method='highs')
    if res.status != 0: return None
    return -res.fun, res.x[:n], res.x[n:2*n]
def cover(glo, ghi, minw, stats, maxboxes=10**7):
    stack = [(glo, ghi)]
    while stack and stats['done']+stats['fail'] < maxboxes:
        lo, hi = stack.pop()
        if lo.sum() >= TWO_PI: stats['out'] += 1; continue                   # no room for g_n > 0
        # symmetry reduction: g_1 is a largest gap (cyclic shifts); skip boxes where some other gap is certainly larger, incl. g_n
        if (lo[1:] > hi[0]).any() or (TWO_PI-hi.sum() > hi[0]): stats['out'] += 1; continue
        c = 0.5*(lo+hi)
        if c.sum() < TWO_PI:
            cert = certificate(c)
            if cert is not None and cert[0] > 0:
                wl = w_lower(lo, hi, cert[1], cert[2])
                if (wl > 0).all():
                    stats['done'] += 1; stats['vol'] += np.prod(hi-lo); stats['minw'] = min(stats['minw'], (hi-lo).max()); continue
        w = hi-lo; i = int(np.argmax(w))
        if w[i] < minw: stats['fail'] += 1; stats['failvol'] += np.prod(w); continue
        m = 0.5*(lo[i]+hi[i]); a = hi.copy(); a[i] = m; b = lo.copy(); b[i] = m
        stack.append((lo, a)); stack.append((b, hi))
if __name__ == "__main__":
    n = int(sys.argv[1]); ncell = int(sys.argv[2]); minw = float(sys.argv[3]); seed = int(sys.argv[4])
    rng = np.random.default_rng(seed); k = 6                               # initial grid: k cells per axis on [0, 2 pi]
    tot = dict(done=0, fail=0, out=0, vol=0.0, failvol=0.0, minw=9.0); t0 = time.time()
    for c in range(ncell):
        idx = rng.integers(0, k, n-1); lo = TWO_PI*idx/k; hi = TWO_PI*(idx+1)/k
        st = dict(done=0, fail=0, out=0, vol=0.0, failvol=0.0, minw=9.0); cover(lo, hi, minw, st, 200000)
        for key in ('done', 'fail', 'out'): tot[key] += st[key]
        tot['vol'] += st['vol']; tot['failvol'] += st['failvol']; tot['minw'] = min(tot['minw'], st['minw'])
        print("cell", idx, st['done'], st['fail'], st['out'], "%.0fs" % (time.time()-t0), flush=True)
    print("TOTAL over %d random cells of %d: proved %d  failed %d  out %d  smallest proved width %.4f  failed volume fraction %.2e  time %.0fs  => extrapolated boxes for all cells: %.2e"
          % (ncell, k**(n-1), tot['done'], tot['fail'], tot['out'], tot['minw'], tot['failvol']/max(tot['vol']+tot['failvol'], 1e-300), time.time()-t0, (tot['done']+tot['fail'])*k**(n-1)/ncell))
