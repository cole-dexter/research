import numpy as np, sys
from local_alpha import quantities
n = int(sys.argv[1])
print("%8s %8s %8s | %9s %9s | %9s %9s | %8s %8s %8s | %s" % ("alpha", "t", "pts", "min|gG|", "max|gG|", "chat<0", "chat>0", "min|ch^|", "minP@cusp", "P<0@cusp", "minN"))
for alpha in [0.01, 0.03, 0.1, 0.2, 0.35, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 5.0, 8.0, 12.0, 20.0, 50.0]:
    t = alpha/(alpha+1)
    g1, g2, be = np.meshgrid(np.linspace(0, np.pi, n+2)[1:-1], np.linspace(0, np.pi, n+2)[1:-1], np.linspace(0, 2*np.pi, 2*n, endpoint=False), indexing='ij')
    phi = [0*g1, g1, g1+g2]
    with np.errstate(all='ignore'):
        Q = quantities([np.cos(p) for p in phi], [np.sin(p) for p in phi], (t*np.cos(be), t*np.sin(be)), alpha)
        lam = np.stack(Q['lam']); ok = (lam > 0).all(0) & (g1+g2 > np.pi) & np.isfinite(lam).all(0)
        ua = Q['a']['knorm2'] >= Q['b']['knorm2']; pk = lambda k: np.where(ua, Q['a'][k], Q['b'][k])
        kn = np.sqrt(pk('knorm2')); tn = np.sqrt(Q['gradG2'])
        qh = pk('q')/(kn*tn); P = pk('dq')*pk('kt')/(kn*kn*tn**3)
        # scale-free version of chat: divide by sum of the three positive weights
        w = sum(np.abs(Q['s'][i])**(4*alpha+3)*np.abs(lam[(i+1)%3]*lam[(i+2)%3])**(4*alpha+2) for i in range(3))
        ch = pk('chat')/(kn*kn*tn*w)
    near = ok & (np.abs(qh) < 0.2)
    print("%8.3f %8.4f %8d | %9.4f %9.4f | %9d %9d | %8.2e %9.3f %8d | %.3f" % (alpha, t, ok.sum(), tn[ok].min(), tn[ok].max(), (ch[ok] < 0).sum(), (ch[ok] > 0).sum(), np.abs(ch[ok]).min(), P[near].min() if near.any() else np.nan, (P[near] < 0).sum(), Q['N'][ok].min()), flush=True)
