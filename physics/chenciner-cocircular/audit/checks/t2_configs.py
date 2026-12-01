"""On RANDOM (non-central) configurations, after the paper's extremal normalisation:
 (i)  generalised balance identities (19) with force residuals, to ~1e-12  [checks Sec. 2 & 4 incl. signs/self-images]
 (ii) separation (5),(6), b<=1
 (iii) quadrature bounds (30) and Sec.8 bounds: L_f<=sum f_L(j), R_g<=b sum g_L(jb), L_A<=sum A(j), L_B, R_A, R_B
 (iv) Sec.5: R_A>=c(b)R_B, L_B>c(b)L_A
 (v) end-to-end: F_L(b) - E >= 0 with E the force-residual combination."""
import numpy as np, sys, warnings
warnings.simplefilter('ignore')
from kern import *
seed=int(sys.argv[1]); NC=int(sys.argv[2]); rng=np.random.default_rng(seed)
def gen():
    n=int(rng.integers(3,61)); fam=rng.integers(0,7)
    if fam==0: th=np.sort(rng.uniform(0,2*np.pi,n)); p=np.exp(rng.normal(0,1,n))
    elif fam==1: # near regular
        e=10**rng.uniform(-7,-0.5); th=2*np.pi*np.arange(n)/n+e*rng.normal(size=n); p=1+e*rng.normal(size=n)*rng.integers(0,2)
        p=np.abs(p)+1e-12
    elif fam==2: # near collisions
        th=rng.uniform(0,2*np.pi,n); k=rng.integers(1,n); idx=rng.choice(n,k,replace=False)
        th[idx]=th[rng.integers(0,n,k)]+10**rng.uniform(-7,-2,k)*rng.normal(size=k); p=np.exp(rng.normal(0,1,n))
    elif fam==3: # very unequal masses
        th=rng.uniform(0,2*np.pi,n); p=10**rng.uniform(-9,0,n)
    elif fam==4: # centred-ish: gaps < pi, masses ~ gaps (mass proportional to local gap -> many near-maximisers)
        g=rng.dirichlet(np.ones(n)*rng.choice([0.3,1,5,50]))*2*np.pi; g0=np.roll(g,-1); th=np.cumsum(g); d=np.minimum(g,np.roll(g,-1))
        p=d*(1-10**rng.uniform(-8,0,n)*rng.uniform(size=n))
    elif fam==5: # regular with one/few different masses or symmetric alternating
        th=2*np.pi*np.arange(n)/n; p=np.ones(n); p[::2]=rng.uniform(0.01,1)
        th=th+ (rng.uniform(-1,1)*np.pi/n*0.9)*(np.arange(n)%2)*rng.integers(0,2)
    else: # everything extreme
        g=10**rng.uniform(-6,0,n); g=g/g.sum()*2*np.pi; g0=np.roll(g,-1); th=np.cumsum(g); p=10**rng.uniform(-6,0,n)
    th=np.mod(th,2*np.pi); o=np.argsort(th); th=th[o]; p=p[o]/p.sum()
    g=np.diff(np.concatenate([th,[th[0]+2*np.pi]]))
    if fam in (4,6): g=g0
    if fam==2: g=np.where(rng.uniform(size=n)<0.3,10**rng.uniform(-9,-2,n),g)
    if np.min(g)<=0: return gen()
    g=g/g.sum()*2*np.pi
    return g,p
def normalise(g,p):
    n=len(g)  # g[i]: gap after body i
    d=np.minimum(g,np.roll(g,1)); i0=np.argmax(p/d); rho=p[i0]/d[i0]; a=p[i0]; dl=d[i0]
    if g[i0]<=np.roll(g,1)[i0]: gg=np.roll(g,-i0); pp=np.roll(p,-i0)
    else:
        gr=np.roll(g,1)[::-1]; pr=p[::-1]; j0=n-1-i0   # reflected: body k'=n-1-k, gap after k' = g[k-1]
        gg=np.roll(gr,-j0); pp=np.roll(pr,-j0)
    gg=gg/dl; assert gg[0]==1.0 and pp[0]==a
    x=np.concatenate([[0.],np.cumsum(gg)[:-1]]); return x,pp/a,gg.sum(),dl,a,rho
def c_(t): return t*(3*t+1)/((t+1)*(3*t+2))
stats=dict(idn=0.,sep=-np.inf,q30=-np.inf,sec5=-np.inf,e2e=-np.inf,sec8=-np.inf); cnt=0; minslack={}
bcount=0
for it in range(NC):
    g,p=gen(); x,q,L,dl,a,rho=normalise(g,p); n=len(x); b=q[1]
    assert x[0]==0 and x[1]==1.0
    # (5),(6)
    gx=np.diff(np.concatenate([x,[L]])); dd=np.minimum(gx,np.roll(gx,1)); stats['sep']=max(stats['sep'],np.max(q/dd-1))
    # circular rows at bodies 0 and 1 (direct, no lift)
    def rows(i):
        t=np.mod(np.delete(x,i)-x[i],L); qq=np.delete(q,i); s=np.sin(np.pi*t/L)
        rad=(qq*np.pi/L/s).sum(); tor=(qq*(-(np.pi/L)**2*np.cos(np.pi*t/L)/s**2)).sum(); return rad,tor
    rad0,tor0=rows(0); rad1,tor1=rows(1)
    xe=x[2:]; qe=q[2:]
    def Lsum(nm): return (qe*tower(nm,L-xe,L)).sum()+tower(nm,L,L)+b*tower(nm,L-1,L)
    def Rsum(nm): return (qe*tower(nm,xe-1,L)).sum()+tower(nm,L-1,L)+b*tower(nm,L,L)
    LA,LB,RA,RB=Lsum('A'),Lsum('B'),Rsum('A'),Rsum('B')
    U1=ker('U',1.0,L); D=ker('k',1.0,L)+2*np.log(2)/L
    e1=LA+RB-(U1+(1-b)*D-tor1+rad0-rad1); e2=LB+RA-(b*U1-(1-b)*D+tor0-(rad0-rad1))
    scale=abs(rad0)+abs(rad1)+abs(tor0)+abs(tor1)+LA+LB+RA+RB
    stats['idn']=max(stats['idn'],abs(e1)/scale,abs(e2)/scale)
    stats['idnL']=max(stats.get('idnL',0),max(abs(e1),abs(e2))/scale/(L*2.2e-16))
    # quadrature bounds
    Lf,Rg=Lsum('f'),Rsum('g')
    Sf=latsum('f',1.0,L); Sg=latsum('g',b,L)
    v30=max((Lf-Sf)/Sf,(Rg-Sg)/Sg); stats['q30']=max(stats['q30'],v30)
    if it%4==0:
        SA1,SB1,SAb,SBb=latsum('A',1.0,L),latsum('B',1.0,L),latsum('A',b,L),latsum('B',b,L)
        stats['sec8']=max(stats['sec8'],(LA-SA1)/SA1,(LB-SB1)/SB1,(RA-SAb)/SAb,(RB-SBb)/SBb)
    stats['sec5']=max(stats['sec5'],(c_(b)*RB-RA)/RB,(c_(b)*LA-LB)/LB)
    E=-tor1-tor0/4+1.25*(rad0-rad1)
    FL=Sf+Sg-(1-b/4)*U1-1.25*(1-b)*D
    stats['e2e']=max(stats['e2e'],(E-FL)/(abs(E)+abs(FL)+1e-300)) # need FL - E >= 0
    if b<1-1e-9: bcount+=1
    cnt+=1
print('seed',seed,'configs',cnt,'with b<1:',bcount)
for k,v in stats.items(): print(f'  {k:5s} max violation = {v:.3e}')
