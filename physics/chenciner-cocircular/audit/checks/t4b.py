import numpy as np, mpmath as mp
from kern import *
c_=lambda t:t*(3*t+1)/((t+1)*(3*t+2))
ts=10**np.linspace(-3,4,281); best=(np.inf,)
for L in np.concatenate([10**np.linspace(np.log10(2),6,121)]):
    v=ker('A',ts,L)/ker('B',ts,L)-c_(ts); i=v.argmin()
    if v[i]<best[0]: best=(v[i],L,ts[i])
print('L>=2: min(A/B-c)=',best)
# the negative value found at small L: recompute in 40 digits
mp.mp.dps=40
def kmp(dens,t,L): return mp.quad(lambda s: mp.tanh(L*s/2)*dens(s)*mp.e**(-s*t),[0,1/L,10/L,1/t,10/t,100/t,1000/t,mp.inf])
pa=lambda s:1-(1+s)*mp.e**(-s); pb=lambda s:s-1+mp.e**(-s)
for L,t in ((0.01,1e4),(0.01,100.),(0.01,1.0),(0.05,3000.),(2.0,1e4),(1e6,1e4)):
    r=kmp(pa,mp.mpf(t),mp.mpf(L))/kmp(pb,mp.mpf(t),mp.mpf(L)); print(' mp: L=%g t=%g  A/B-c = %s   (float: %.3e)'%(L,t,mp.nstr(r-c_(mp.mpf(t)),6),ker('A',t,L)/ker('B',t,L)-c_(t)))
