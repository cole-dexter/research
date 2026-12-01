"""Float cross-check of the certified boxes against the Python reference (local2.py):
 (1) volumes: boxes tile the initial cells exactly; (2) random points of K (fundamental domain) must lie in
 'proved' boxes, never in 'outside' boxes; (3) at random points of proved boxes the reference signs agree."""
import numpy as np, sys
from local2 import quantities2
class NM: sqrt = staticmethod(np.sqrt); zero = 0.0; one = 1.0
rng = np.random.default_rng(0)
for chart, fn, lo, hi in ((0, 'boxes_A.txt', [2.0943951013931953, np.pi/2-1e-9, 0], [2.95, np.pi, 2*np.pi]), (1, 'boxes_B.txt', [2.94, 0, 0], [np.pi, 1, 2*np.pi])):
    B = np.loadtxt(fn); st = B[:,0].astype(int); L = B[:,1::2]; H = B[:,2::2]
    vol = np.prod(H-L, 1).sum(); print("chart", chart, "boxes", len(B), "total volume %.9f vs cell volume %.9f" % (vol, np.prod(np.array(hi)-np.array(lo))))
    M = 200000; P = rng.uniform(lo, hi, (M, 3))
    g1 = P[:,0]; be = P[:,2]
    with np.errstate(all='ignore'):
        if chart == 0:
            g2 = P[:,1]; ph3 = g1+g2
            cu = [np.ones(M), np.cos(g1), np.cos(ph3)]; su = [np.zeros(M), np.sin(g1), np.sin(ph3)]
            mu = (np.cos(be)/3, np.sin(be)/3)
            Q = quantities2(cu, su, mu, NM); lam = np.stack(Q['lam'])
            g3 = 2*np.pi-g1-g2
            inK = (lam > 0).all(0) & (g1 >= g2) & (g2 >= g3) & (g1 < np.pi)
        else:
            a = P[:,1]; e2 = np.exp(2j*g1); e12 = a+(1-a)*e2; m_ = np.exp(1j*be)/3; d = m_-e12
            qa = abs(d)**2; qb = (e12.conj()*d).real; qc = abs(e12)**2-1; t = (np.sqrt(qb*qb-qa*qc)-qb)/qa; e3 = e12+t*d
            s3 = -np.sqrt((1-e3.real)/2); c3 = e3.imag/(2*s3)
            cu = [np.ones(M), np.cos(g1), c3]; su = [np.zeros(M), np.sin(g1), s3]
            # reference lambda from mu by areas must agree with the chart's lambda (checks the chart construction)
            Q = quantities2(cu, su, (m_.real, m_.imag), NM); lam = np.stack(Q['lam'])
            lamB = np.stack([a*(1-1/t), (1-a)*(1-1/t), 1/t])
            good = np.isfinite(lam).all(0) & (np.abs(np.sin(g1)) > 1e-3)
            print("  chart-1 lambda consistency (max abs diff where well conditioned): %.2e" % np.abs(lam-lamB)[:,good].max())
            s = np.stack(Q['s']); inK = (lamB > 0).all(0) & (s[0] > 0) & (s[1] > 0)
        ua = Q['a']['knorm2'] >= Q['b']['knorm2']; pk = lambda k: np.where(ua, Q['a'][k], Q['b'][k])
        okref = (Q['gradG2'] > 0) & (pk('chat') < 0) & ((np.abs(pk('q')) > 0) )
    # locate boxes: brute force in chunks
    idx = np.full(M, -1)
    order = np.argsort(L[:,0])
    for i0 in range(0, M, 2000):
        p = P[i0:i0+2000]
        inside = (p[:,None,:] >= L[None,:,:]).all(2) & (p[:,None,:] <= H[None,:,:]).all(2)
        idx[i0:i0+2000] = np.where(inside.any(1), inside.argmax(1), -1)
    print("  sample points located:", int((idx >= 0).sum()), "/", M, " in K:", int(inK.sum()),
          " K points in 'outside' boxes:", int((inK & (st[idx] == 0)).sum()), " K points in proved boxes with reference signs wrong:", int((inK & (st[idx] == 1) & ~okref).sum()))
    pr = (st[idx] == 1) & np.isfinite(Q['gradG2'])
    print("  points in proved boxes:", int(pr.sum()), " reference: gradG2>0 fails", int((pr & ~(Q['gradG2'] > 0)).sum()), " chat<0 fails", int((pr & ~(pk('chat') < 0)).sum()))
