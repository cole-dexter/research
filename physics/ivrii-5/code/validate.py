"""Numerical validation of jets.py: compare the truncated series for the orbit z_3,z_4,... with a direct
ray-tracing of the billiard in mirrors gamma_j(z) = P_j + e_{j-1} l_{j-1} (p_j+i)(z + i h_j(z))."""
import sys, random, cmath
from flint import fmpq
from jets import Jets, rational_polygon
import mpmath as mp
mp.mp.dps = 40
k=int(sys.argv[1]); N=int(sys.argv[2])
F=fmpq
sh={3:([0,F(3,2),-2],[1]),4:([0,F(3,4),F(5,2),-F(7,5)],[1,F(6,5)]),5:([0,F(1,3),F(6,5),F(7,2),-F(5,4)],[1,F(6,5),F(4,5)])}[k]
p,q=rational_polygon(k,*sh)
J=Jets(k,N,p,q)
random.seed(1)
bval={n:fmpq(random.randint(-9,9),70) for n in J.jetnames}
J.return_map()
def ev(poly,u,v):
    s=mp.mpf(0)
    for e,c in poly.to_dict().items():
        t=mp.mpf(int(c.p))/int(c.q)*u**int(e[0])*v**int(e[1])
        for i,nm in enumerate(J.names[2:]):
            if e[2+i]: t*= (mp.mpf(int(bval[nm].p))/int(bval[nm].q))**int(e[2+i])
        s+=t
    return s
fl=lambda x: mp.mpf(int(x.p))/int(x.q)
pp=[fl(x) for x in p]; qq=[fl(x) for x in q]
# polygon: l_k=1, l_j=q_{j+1}..q_k ; e_j = e_{j-1}(p_j+i)/(p_j-i); e_0 := e_k
ell=[mp.mpf(1)]*k
for j in range(k-2,-1,-1): ell[j]=qq[j+1]*ell[j+1]
e=[None]*k; e[k-1]=mp.mpc(1)
for j in range(k): e[j]=e[j-1]*mp.mpc(pp[j],1)/mp.mpc(pp[j],-1)
P=[mp.mpc(0)]
for j in range(k-1): P.append(P[-1]+ell[j]*e[j])
print('polygon closure defect', abs(P[-1]+ell[k-1]*e[k-1]-P[0]), ' e_k back to 1:', abs(e[k-1]-1))
def h(j,z): return sum(fl(bval['b%d%d'%(j+1,n)])*z**n for n in range(2,N+2))
def gam(j,z): return P[j]+e[j-1]*ell[j-1]*mp.mpc(pp[j],1)*mp.mpc(z,h(j,z))
def dgam(j,z): return mp.diff(lambda t: gam(j,t), z)
def reflect(j,zprev,z):
    a=gam(j-1 if j>0 else k-1,zprev); b=gam(j,z); tau=dgam(j,z)
    d=(b-a); dout=tau*tau*mp.conj(d)          # direction after reflection (non-normalised)
    jn=(j+1)%k
    f=lambda t: mp.im((gam(jn,mp.re(t))-b)*mp.conj(dout))
    return mp.findroot(f, 0)
for eps in [mp.mpf('1e-6'), mp.mpf('1e-7')]:
    u,v=eps*mp.mpf('0.7'),-eps*mp.mpf('0.4')
    zs=[u,v]
    for j in range(1,k+1): zs.append(reflect(j%k,zs[-2],zs[-1]))
    errs=[abs(zs[i]-ev(J.zs[i],u,v)) for i in range(2,k+2)]
    print('eps',eps,'errors series-vs-raytrace', [mp.nstr(x,3) for x in errs])
