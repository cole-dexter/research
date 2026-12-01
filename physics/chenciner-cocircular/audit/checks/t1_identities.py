import numpy as np, mpmath as mp, sys
from kern import *
rng=np.random.default_rng(1)
# CVZ check vs mpmath on the kernel integrals
mp.mp.dps=30; worst=0
for _ in range(60):
    L=float(10**rng.uniform(np.log10(2),4)); t=float(10**rng.uniform(-2,3))
    for nm,dens in (('k',lambda s:1),('U',lambda s:s),('A',lambda s:1-(1+s)*mp.e**(-s)),('B',lambda s:s-1+mp.e**(-s))):
        ex=mp.quad(lambda s: mp.tanh(L*s/2)*dens(s)*mp.e**(-s*t),[0,1/L,10/L,1/t,10/t,100/t,mp.inf])
        worst=max(worst,abs(float(ex)-float(ker(nm,t,L)))/abs(float(ex)))
print('kernel(CVZ) vs mp.quad of Laplace integral, max rel err',worst)
# (14): sum_j k(|t+jL|) = pi/L csc(pi t/L);   (15)
w=0
for _ in range(20000):
    L=10**rng.uniform(np.log10(2),5); t=rng.uniform(0,1)*L; t=min(max(t,1e-6*L),L*(1-1e-6))
    lhs=tower('k',t,L)+tower('k',L-t,L); rhs=np.pi/L/np.sin(np.pi*t/L)
    w=max(w,abs(lhs-rhs)/rhs)
print('(14) max rel err',w)
w=0
for L in 10**rng.uniform(np.log10(2),5,2000):
    S=2*(tower('k',L,L)); w=max(w,abs(S-2*np.log(2)/L)*L)   # 2 sum_{j>=1} k(jL) = 2*tower(L)
print('(15) max rel err',w)
# lattice sums: quad vs direct summation
for L,d in ((2.5,1.0),(7.0,0.73),(40.,1.0),(1000.,0.9)):
    for nm in 'ABfg':
        j=np.arange(1,400001)*d; direct=d*ker(nm,j,L).sum(); tail=d*ker(nm,j[-1]+d/2,L)*0  # tail O(J^-3)
        print(L,d,nm,latsum(nm,d,L),direct)
# telescoping: sum A+B = U(1)
for L in (2.0,3.3,17.,500.):
    print('sum(A+B)(j)-U(1):',latsum('A',1,L)+latsum('B',1,L)-ker('U',1.0,L), ' F_L(1)=',latsum('f',1,L)+latsum('g',1,L)-0.75*ker('U',1.0,L))
