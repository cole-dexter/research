import sys; sys.path.insert(0,'/home/user/research/physics/chenciner-cocircular/audit/checks')
import numpy as np
from kern import ker, INF, latsum
rng=np.random.default_rng(5)
# D1 csc Mittag-Leffler
x=0.37; n=np.arange(1,2000001); print("D1", np.pi/np.sin(np.pi*x), 1/x+np.sum((-1.0)**n*(1/(x-n)+1/(x+n))))
for trial in range(4):
    n=int(rng.integers(3,7)); L=float(rng.uniform(2.5,9)); b=float(rng.uniform(.3,1))
    xs=np.concatenate([[0,1],np.sort(rng.uniform(1.2,L-0.2,n-2))]); q=np.concatenate([[1,b],rng.uniform(.2,1.5,n-2)])
    M=np.arange(0,40000)
    k=lambda t: ker('k',t,L); U=lambda t: ker('U',t,L)
    S=2*np.log(2)/L
    def Ls(phi): return sum(q[j]*phi((M+1)*L-xs[j]).sum() for j in range(n))
    def Rs(phi): return sum(q[j]*phi(xs[j]-1+(M+(1 if j<2 else 0))*L).sum() for j in range(n))
    h=lambda t: np.pi/L/np.abs(np.sin(np.pi*t/L))
    T=lambda t: (np.pi/L)**2*np.cos(np.pi*t/L)/(np.sin(np.pi*t/L)*np.abs(np.sin(np.pi*t/L)))
    row0=sum(q[j]*h(xs[j]-xs[0]) for j in range(n) if j!=0)
    row1=sum(q[j]*h(xs[j]-xs[1]) for j in range(n) if j!=1)
    print("row0",row0, Ls(k)+Rs(lambda t:k(t+1))+b*k(1.)-S, " row1",row1, Rs(k)+Ls(lambda t:k(t+1))+k(1.)-b*S)
    t0=sum(q[j]*T(xs[j]-xs[0]) for j in range(n) if j!=0)
    t1=sum(q[j]*T(xs[j]-xs[1]) for j in range(n) if j!=1)
    print("tor0",t0, b*U(1.)+Rs(lambda t:U(t+1))-Ls(U), " tor1",t1, Rs(U)-U(1.)-Ls(lambda t:U(t+1)))
# F3: Gamma_L(b)-Gamma_L(1) <= Gamma_inf(b)-Gamma_inf(1)
g=INF['g']; j=np.arange(1,400001)
Gi=lambda b: b*g(j*b).sum()
for L in (2.0,2.5,4,10):
    for b in (.7,.8,.95):
        print("F3",L,b, latsum('g',b,L)-latsum('g',1.,L), Gi(b)-Gi(1.), (13/9)*(1-b))
