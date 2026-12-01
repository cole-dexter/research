"""40-digit check of the chain (2)->(7)->(16)->(19) with force residuals, starting from RAW planar force vectors,
on extreme random configurations (near-collisions: L up to ~1e9, mass ratios 1e-9, n up to 60)."""
import mpmath as mp, numpy as np
mp.mp.dps=45; N=70
def cvz(n):
    d=(3+mp.sqrt(8))**n; d=(d+1/d)/2; b=mp.mpf(-1); c=-d; w=[]
    for k in range(n):
        c=b-c; w.append(c/d); b=(k+n)*(k-n)*b/((k+mp.mpf(1)/2)*(k+1))
    return w
W=cvz(N)
INF={'k':lambda t:1/t,'U':lambda t:1/t**2,'A':lambda t:1/(t*(t+1)**2),'B':lambda t:1/(t**2*(t+1))}
def tower(nm,t,L): return mp.fsum(W[m]*INF[nm](t+m*L) for m in range(N))
ker=lambda nm,t,L: 2*tower(nm,t,L)-INF[nm](t)
rng=np.random.default_rng(3); worst=0
for it in range(150):
    n=int(rng.integers(3,61)); mode=it%3
    g=[mp.mpf(float(v)) for v in (10**rng.uniform(-9 if mode==0 else -3,0,n))]
    if mode==2: g=[mp.mpf(1)+mp.mpf(float(v)) for v in 1e-6*rng.normal(size=n)]
    tot=mp.fsum(g); g=[2*mp.pi*v/tot for v in g]
    p=[mp.mpf(float(v)) for v in (10**rng.uniform(-9 if mode<2 else -0.01,0,n))]; ps=mp.fsum(p); p=[v/ps for v in p]
    d=[min(g[i],g[i-1]) for i in range(n)]; i0=max(range(n),key=lambda i:p[i]/d[i]); a=p[i0]; dl=d[i0]
    if g[i0]<=g[i0-1]: gg=[g[(i0+k)%n] for k in range(n)]; pp=[p[(i0+k)%n] for k in range(n)]
    else: gg=[g[(i0-1-k)%n] for k in range(n)]; pp=[p[(i0-k)%n] for k in range(n)]
    x=[mp.mpf(0)]
    for k in range(n-1): x.append(x[-1]+gg[k]/dl)
    q=[v/a for v in pp]; L=2*mp.pi/dl; b=q[1]; assert abs(x[1]-1)<mp.mpf(10)**-35 and b<=1
    # raw planar forces in the normalised orientation
    th=[dl*v for v in x]; u=[mp.expjpi(t/mp.pi) for t in th]
    def force(i):
        F=mp.fsum(pp[j]*(u[j]-u[i])/abs(u[j]-u[i])**3 for j in range(n) if j!=i)
        radial=mp.re(F*mp.conj(u[i])); tang=mp.re(F*mp.conj(1j*u[i])); return radial,tang
    r0,t0=force(0); r1,t1=force(1)
    rad0,rad1=-2*dl/a*r0,-2*dl/a*r1          # = (delta/a)(Kp)_i
    tor0,tor1=-dl**2/a*t0,-dl**2/a*t1        # = sum q_j h_L'(x_j-x_i)
    def Ls(nm): return mp.fsum(q[j]*tower(nm,L-x[j],L) for j in range(2,n))+tower(nm,L,L)+b*tower(nm,L-1,L)
    def Rs(nm): return mp.fsum(q[j]*tower(nm,x[j]-1,L) for j in range(2,n))+tower(nm,L-1,L)+b*tower(nm,L,L)
    LA,LB,RA,RB=Ls('A'),Ls('B'),Rs('A'),Rs('B'); U1=ker('U',mp.mpf(1),L); D=ker('k',mp.mpf(1),L)+2*mp.log(2)/L
    e1=LA+RB-(U1+(1-b)*D-tor1+rad0-rad1); e2=LB+RA-(b*U1-(1-b)*D+tor0-(rad0-rad1))
    sc=abs(rad0)+abs(tor0)+abs(tor1)+LA+LB+RA+RB
    worst=max(worst,abs(e1)/sc,abs(e2)/sc)
print('configs 150 (n<=60, L up to %s): max relative error of generalised (19) from raw forces = %s'%('~1e9+',mp.nstr(worst,5)))
