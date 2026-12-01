import numpy as np, sys
from local import quantities
class NM:
    sin = staticmethod(np.sin); cos = staticmethod(np.cos); sqrt = staticmethod(np.sqrt); zero = 0.0; one = 1.0
n = int(sys.argv[1])
# directions: phi_1 = 0, phi_2 = g1, phi_3 = g1 + g2, gaps g1, g2, g3 = 2pi - g1 - g2 all in (0, pi)
g1, g2, be = np.meshgrid(np.linspace(0, np.pi, n+2)[1:-1], np.linspace(0, np.pi, n+2)[1:-1], np.linspace(0, 2*np.pi, 2*n, endpoint=False), indexing='ij')
ok = (g1 + g2 > np.pi)
with np.errstate(all='ignore'):
    Q = quantities([0*g1, g1, g1+g2], be, NM)
    lam = np.stack(Q['lam']); ok &= (lam > 0).all(0)
    r = np.stack(Q['r']); R = 1/np.sum(lam/r, 0)          # length scale
    tn = np.sqrt(Q['gradG2'])
    I1 = tn*R
    res = {}
    for nme in ("a", "b"):
        o = Q[nme]; kn = np.sqrt(o['knorm2'])
        qh = o['q']/(kn*tn)                                  # sin of angle between k and tau
        # d/ds of the normalised q along unit speed, times R (use the representation's own dq; exact where q = 0)
        dqh = o['dq']/(kn*tn*tn)*R
        zeta = lam*r**3
        Lh = np.stack(o['L0'])*zeta/kn                       # scale-free dual vector (components sum to 0 on the fold)
        ch = o['c']/(o['knorm2']*tn) * R / np.sum(Lh**2, 0) / np.sum(zeta, 0)*np.prod(zeta, 0)**(0) 
        res[nme] = (qh, dqh, ch, kn)
print("points in K:", int(ok.sum()), "max |G0| (should be 0):", np.nanmax(np.abs(Q['G0'][ok])))
print("I1 = |grad G| R : min %.4g  max %.4g" % (I1[ok].min(), I1[ok].max()))
# choose per point the better-conditioned kernel representation
use_a = res['a'][3] >= res['b'][3]
qh = np.where(use_a, res['a'][0], res['b'][0]); dqh = np.where(use_a, res['a'][1], res['b'][1]); ch = np.where(use_a, res['a'][2], res['b'][2])
cusp = np.maximum(np.abs(qh), np.abs(dqh))
print("cusp nondegeneracy max(|q|,|dq|): min %.4g" % cusp[ok].min())
print("c: sign counts", int((ch[ok] > 0).sum()), int((ch[ok] < 0).sum()), " min|c| %.4g  max|c| %.4g" % (np.abs(ch[ok]).min(), np.abs(ch[ok]).max()))
np.save("scan_%d.npy" % n, np.stack([g1[ok], g2[ok], be[ok], I1[ok], qh[ok], dqh[ok], ch[ok], lam[0][ok], lam[1][ok], lam[2][ok]]))
