import numpy as np, sys
from local2 import quantities2
class NM: sqrt = staticmethod(np.sqrt); zero = 0.0; one = 1.0
n = int(sys.argv[1]); edge = len(sys.argv) > 2
lin = (lambda a, b, n: np.linspace(a, b, n)) if edge else (lambda a, b, n: np.linspace(a, b, n+2)[1:-1])
g1, g2, be = np.meshgrid(lin(0, np.pi, n), lin(0, np.pi, n), np.linspace(0, 2*np.pi, 2*n, endpoint=False), indexing='ij')
phi = [0*g1, g1, g1+g2]
with np.errstate(all='ignore'):
    Q = quantities2([np.cos(p) for p in phi], [np.sin(p) for p in phi], (np.cos(be)/3, np.sin(be)/3), NM)
    lam = np.stack(Q['lam']); s = np.stack(Q['s'])
    ok = (lam >= -1e-12).all(0) & (s >= -1e-12).all(0) & np.isfinite(lam).all(0) & (g1+g2 >= np.pi-1e-12)
    use_a = Q['a']['knorm2'] >= Q['b']['knorm2']
    pick = lambda key: np.where(use_a, Q['a'][key], Q['b'][key])
    kn = np.sqrt(pick('knorm2')); tn = np.sqrt(Q['gradG2'])
    qh = pick('q')/(kn*tn); dqh = pick('dq')/(kn*tn*tn); ch = pick('chat')/(kn*kn*tn)
print("points:", int(ok.sum()), " max|G0| %.2e" % np.nanmax(np.abs(Q['G0'][ok])), " N: min %.4f max %.4f" % (Q['N'][ok].min(), Q['N'][ok].max()))
print("|grad G|: min %.4f max %.4f" % (tn[ok].min(), tn[ok].max()))
print("max(|q|,|dq|): min %.4f" % np.maximum(np.abs(qh), np.abs(dqh))[ok].min())
print("chat: #pos %d #neg %d  min|chat| %.3e max|chat| %.3e" % ((ch[ok] > 0).sum(), (ch[ok] < 0).sum(), np.abs(ch[ok]).min(), np.abs(ch[ok]).max()))
i = np.argmin(np.where(ok, np.abs(ch), np.inf)); print("argmin chat at g1,g2,beta = %.4f %.4f %.4f lam=%s s=%s" % (g1.flat[i], g2.flat[i], be.flat[i], lam.reshape(3, -1)[:, i].round(4), s.reshape(3, -1)[:, i].round(4)))
