import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def fib_sphere(k):
    i=np.arange(k)+0.5
    phi=np.arccos(1-2*i/k); th=np.pi*(1+5**0.5)*i
    return np.stack([np.cos(th)*np.sin(phi),np.sin(th)*np.sin(phi),np.cos(phi)],1)
U=fib_sphere(3000)
def profile(A, S=400000):
    # A: 3x4x4 symmetric
    X=rng.normal(size=(S,4)); X/=np.linalg.norm(X,axis=1,keepdims=True)
    Y=np.einsum('kij,si,sj->sk',A,X,X)
    mag=np.linalg.norm(Y,axis=1)
    d=Y/np.maximum(mag[:,None],1e-300)
    best=np.zeros(len(U))
    # assign to nearest direction
    for c in range(0,S,50000):
        dd=d[c:c+50000]; mm=mag[c:c+50000]
        idx=np.argmax(dd@U.T,axis=1)
        np.maximum.at(best,idx,mm)
    return best
def rand_struct():
    # Q(p,r)=2M(p)r+N(r): zero on plane p
    A=np.zeros((3,4,4))
    M1=rng.normal(size=(3,2)); M2=rng.normal(size=(3,2))
    for k in range(3):
        # cross terms p_i r_j : coefficient 2*M_i[k,j] -> symmetric entries M_i[k,j]
        for j in range(2):
            A[k,0,2+j]=A[k,2+j,0]=M1[k,j]
            A[k,1,2+j]=A[k,2+j,1]=M2[k,j]
        Nk=rng.normal(size=(2,2)); Nk=(Nk+Nk.T)/2
        A[k,2:,2:]=Nk
    return A
res=[]
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 30):
    A=rand_struct()
    b=profile(A)
    res.append((b.min()/b.max(), (b==0).sum()))
    print(trial, round(b.min()/b.max(),5), (b<1e-12).sum(), flush=True)
