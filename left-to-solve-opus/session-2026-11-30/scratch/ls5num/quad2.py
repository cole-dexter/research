import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]))
def fib_sphere(k):
    i=np.arange(k)+0.5
    phi=np.arccos(1-2*i/k); th=np.pi*(1+5**0.5)*i
    return np.stack([np.cos(th)*np.sin(phi),np.sin(th)*np.sin(phi),np.cos(phi)],1)
U=fib_sphere(800)
X=rng.normal(size=(1500000,4)); X/=np.linalg.norm(X,axis=1,keepdims=True)
def profile(A):
    best=np.zeros(len(U))
    for c in range(0,len(X),100000):
        xx=X[c:c+100000]
        Y=np.einsum('kij,si,sj->sk',A,xx,xx)
        mag=np.linalg.norm(Y,axis=1)
        d=Y/np.maximum(mag[:,None],1e-300)
        idx=np.argmax(d@U.T,axis=1)
        np.maximum.at(best,idx,mag)
    return best
def struct():
    A=np.zeros((3,4,4))
    A[0,0,1]=A[0,1,0]=0.5; A[1,0,2]=A[1,2,0]=0.5
    for k in range(3):
        S=rng.integers(-2,3,size=(3,3)).astype(float); S=(S+S.T)/2
        A[k,1:,1:]+=S
    return A
out=[]
for t in range(int(sys.argv[2])):
    A=struct()
    b=profile(A)
    r=b.min()/b.max()
    out.append(r)
    if 0<r<0.02: print("cand",t,r,A[:,1:,1:].tolist(),flush=True)
print("zero-bins(nonsurj or undersampled):",sum(1 for r in out if r==0),"small:",sum(1 for r in out if 0<r<0.02),"n",len(out))
