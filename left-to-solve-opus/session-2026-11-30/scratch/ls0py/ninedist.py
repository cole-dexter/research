import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]))
best=0
shifts=np.array([[a,b,c] for a in (-1,0,1) for b in (-1,0,1) for c in (-1,0,1)])
for trial in range(int(sys.argv[2])):
    # random unimodular lattice: A = random SL3-ish scaled
    if trial%2==0:
        A=np.eye(3)
    else:
        M=rng.normal(size=(3,3)); M/=abs(np.linalg.det(M))**(1/3); A=M
    Ainv=np.linalg.inv(A)
    al=rng.random(3)
    N=int(rng.integers(5,120))
    for NN in [N]:
        diffs=np.arange(-(NN-1),NN)[:,None]*al[None,:]  # (m-n)*alpha
        # reduce in lattice coords
        coords=diffs@Ainv.T
        frac=coords-np.round(coords)
        # candidate lattice shifts near
        best_d=np.full(len(diffs),np.inf)
        for s in shifts:
            v=(frac+s)@A.T
            d=np.sqrt((v**2).sum(1))
            best_d=np.minimum(best_d,d)
        # note: for skewed A, 27 shifts after rounding may not suffice; use LLL-free check only for A=I mostly
        td=dict(zip(range(-(NN-1),NN),best_d))
        vals=[]
        for n in range(1,NN+1):
            ds=[td[m-n] for m in range(1,NN+1) if td[m-n]>1e-12]
            if ds: vals.append(min(ds))
        vals=np.array(vals)
        u=np.unique(np.round(vals,9))
        if len(u)>best:
            best=len(u); print(trial,NN,best,A.round(3).tolist() if trial%2 else "I",al.tolist()); sys.stdout.flush()
print("max",best)
