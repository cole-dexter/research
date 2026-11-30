import numpy as np, itertools
def run(n, rhos):
    N=2**n
    pts=np.array([[ (x>>i)&1 for i in range(n)] for x in range(N)])
    ham=(pts[:,None,:]!=pts[None,:,:]).sum(-1)
    worst={}
    for rho in rhos:
        K=((1+rho)/2)**(n-ham)*((1-rho)/2)**ham
        dict_f=pts[:,0].astype(float)
        def stabs(f):
            t=K@f; t=np.clip(t,0,1)
            Phi=lambda u: 2*u-2*np.sqrt(u)
            return Phi(t).mean(), (Phi(t)+Phi(1-t)).mean()
        d1,d2=stabs(dict_f)
        best1=-1e9;best2=-1e9;arg1=arg2=None
        for S in itertools.combinations(range(N),N//2):
            if 0 not in S: continue  # complement symmetry for symmetric; for asym need both
            for comp in (False,True):
                f=np.zeros(N); f[list(S)]=1
                if comp: f=1-f
                s1,s2=stabs(f)
                if s1-d1>best1: best1=s1-d1; arg1=(S,comp)
                if s2-d2>best2: best2=s2-d2; arg2=(S,comp)
        worst[rho]=(best1,best2,arg1 if best1>1e-12 else None,arg2 if best2>1e-12 else None)
    return worst
for n in [2,3]:
    r=run(n,[0.1,0.3,0.5,0.7,0.9,0.99])
    for k,v in r.items(): print(n,k,v)
