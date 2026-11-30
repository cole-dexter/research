import numpy as np, itertools
def run(n,rhos):
    N=2**n
    pts=np.array(list(itertools.product([0,1],repeat=n)))
    ham=(pts[:,None,:]!=pts[None,:,:]).sum(-1)
    best={}
    Ks={r: ((1+r)/2)**(n-ham)*((1-r)/2)**ham for r in rhos}
    Phi=lambda t: 2*t-2*np.sqrt(np.clip(t,0,None))
    dic=(pts[:,0]==1).astype(float)
    ref={}
    for r in rhos:
        T=Ks[r]@dic
        ref[r]=(Phi(T).mean(), (Phi(T)+Phi(1-T)).mean())
    worst=[-1e9,-1e9,None,None]
    for S in itertools.combinations(range(N),N//2):
        f=np.zeros(N); f[list(S)]=1
        for r in rhos:
            T=Ks[r]@f
            a=Phi(T).mean()-ref[r][0]; b=(Phi(T)+Phi(1-T)).mean()-ref[r][1]
            if a>worst[0]: worst[0]=a; worst[2]=(S,r)
            if b>worst[1]: worst[1]=b; worst[3]=(S,r)
    return worst
for n in (2,3,4):
    print(n, run(n,[0.05,0.1,0.2,0.3,0.5,0.7,0.9,0.95,0.99]))
