"""Non-rigorous estimate of the spectral gap of single-site heat-bath dynamics for the classical
measure mu ~ prod_<xy> (1 + n_x.n_y) on S^2 (sublattice-flipped form of |Psi_VBS|^2 for the
spin-2 square-lattice AKLT state, valid on even tori).  Time unit: each site refreshed at rate 1.
Aronow-Lopatto Thm 3.5 (b=1): gap(H_AKLT) >= (g_1/2) * gap_classical, g_1 = (43-3*sqrt(193))/28."""
import numpy as np, sys, time
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 1)
L=int(sys.argv[1]); T=int(sys.argv[2]); q=0.25
n=rng.normal(size=(L,L,3)); n/=np.linalg.norm(n,axis=2,keepdims=True)
ii,jj=np.indices((L,L)); par=(ii+jj)%2
def unif(k):
    v=rng.normal(size=(k,3)); return v/np.linalg.norm(v,axis=1,keepdims=True)
def update(mask):
    idx=np.argwhere(mask); 
    if len(idx)==0: return
    i,j=idx[:,0],idx[:,1]
    w=np.stack([n[(i+1)%L,j],n[(i-1)%L,j],n[i,(j+1)%L],n[i,(j-1)%L]],axis=1)  # k,4,3
    W=np.linalg.norm(w.sum(1),axis=1); bound=((4+W)/4)**4
    out=np.empty((len(idx),3)); todo=np.arange(len(idx))
    while len(todo):
        c=unif(len(todo)); f=np.prod(1+np.einsum('kad,kd->ka',w[todo],c),axis=1)
        acc=rng.random(len(todo))*bound[todo]<f
        out[todo[acc]]=c[acc]; todo=todo[~acc]
    n[i,j]=out
def sweep_unit():   # advances time by 1 (each site gets on average 1 update)
    for _ in range(int(round(2/q))):
        s=rng.integers(2); update((par==s)&(rng.random((L,L))<q))
t0=time.time()
for _ in range(200): sweep_unit()
M=np.empty((T,3)); En=np.empty(T); Mk=np.empty((T,3),dtype=complex)
ph=np.exp(2j*np.pi*ii/L)
for t in range(T):
    sweep_unit(); M[t]=n.sum((0,1)); Mk[t]=(n*ph[...,None]).sum((0,1))
    En[t]=(n*np.roll(n,1,0)).sum()+(n*np.roll(n,1,1)).sum()
def acf(x,maxlag):
    x=x-x.mean(0); return np.array([np.mean(np.sum(x[:len(x)-k]*np.conj(x[k:]),axis=-1)).real for k in range(maxlag)])
for name,x in [('M(k=0)',M),('M(kmin)',Mk),('E',En[:,None])]:
    a=acf(x,70); a/=a[0]
    ks=[k for k in range(5,70) if a[k]>0.05]
    rate=-np.polyfit(ks,np.log(a[ks]),1)[0] if len(ks)>2 else float('nan')
    print(name,'acf[1..8]=',np.round(a[1:9],4),'fit rate=%.3f'%rate, 'local rates',np.round(-np.log(np.clip(a[1:7]/a[0:6],1e-9,None)),3))
print('<n_x.n_y> nn =',En.mean()/(2*L*L),' chi=<M^2>/N=',(M**2).sum(1).mean()/(L*L),' time %.0fs'%(time.time()-t0))
