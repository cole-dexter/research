# Separately written recount (no shared code): Newton from many starts incl. log-spaced starts round each obstruction point; plain numpy.
import sys, json, numpy as np
from fractions import Fraction as F
def load(d):
    f=lambda s: float(F(s))
    m=[np.array([f(x) for x in q]) for q in d["m"]]; p=[np.array([f(a)+1j*f(b) for a,b in q]) for q in d["p"]]
    y=f(d["y"][0])+1j*f(d["y"][1]); K=len(m)
    b=np.zeros((K,K))
    if K==2: b[0,1]=f(d["beta"])
    elif K>2:
        t=[f(x) for x in d["t"]]
        for i in range(K):
            for j in range(i+1,K): b[i,j]=(t[j]-t[i])/(t[j]*(1-t[i]))
    return m,p,b,y
def F_J(x,S):
    m,p,b,y=S; K=len(m); al=[];A=[];B=[]
    for k in range(K):
        X=x+0; U=np.ones_like(x); V=np.zeros_like(x)
        for j in range(k): X=X-b[j,k]*al[j]; U=U-b[j,k]*A[j]; V=V-b[j,k]*B[j]
        d=X[None]-p[k][:,None]; r=(m[k][:,None]/d).sum(0); r1=-(m[k][:,None]/d**2).sum(0)
        al.append(np.conj(r)); A.append(np.conj(r1*V)); B.append(np.conj(r1*U))
    return x-sum(al)-y,1-sum(A),-sum(B)
def recount(d,N=200000,seed=1):
    S=load(d); rng=np.random.default_rng(seed); m,p,b,y=S; K=len(m)
    R=3*(1+abs(y)+max(abs(q).max() for q in p)+sum(q.sum() for q in m)**.5)
    # obstruction points: masses of plane 1, and preimages of others found by Newton on x_k-p
    cen=[*p[0]]; st=[(rng.uniform(-R,R,N)+1j*rng.uniform(-R,R,N)),0.3*R*(rng.normal(size=N)+1j*rng.normal(size=N))*.3]
    for k in range(1,K):
        for l in range(len(p[k])):
            S2=([*m[:k]],[*p[:k]],b[:k,:k],0)
            # x_k = x - sum b[j,k] a_j : use general routine by finite recursion
            x=np.concatenate([st[0][:4000],p[0][0]+m[0].max()**.5*(rng.normal(size=4000)+1j*rng.normal(size=4000))*1.5])
            for _ in range(60):
                al=[];A=[];B=[]
                for kk in range(k+1):
                    X=x+0;U=np.ones_like(x);V=np.zeros_like(x)
                    for j in range(kk): X=X-b[j,kk]*al[j];U=U-b[j,kk]*A[j];V=V-b[j,kk]*B[j]
                    if kk==k: break
                    dd=X[None]-p[kk][:,None]; r=(m[kk][:,None]/dd).sum(0); r1=-(m[kk][:,None]/dd**2).sum(0)
                    al.append(np.conj(r));A.append(np.conj(r1*V));B.append(np.conj(r1*U))
                f=X-p[k][l]; D=abs(U)**2-abs(V)**2; x=x-(np.conj(U)*f-V*np.conj(f))/D
            x=x[np.isfinite(x)&(abs(f)<1e-9)]
            for q in np.unique(np.round(x,8)): cen.append(q)
    for c in cen: st.append(c+10**rng.uniform(-7,.5,20000)*np.exp(2j*np.pi*rng.uniform(size=20000)))
    x=np.concatenate(st)
    with np.errstate(all='ignore'):
        for _ in range(80):
            f,U,V=F_J(x,S); D=abs(U)**2-abs(V)**2; x=x-(np.conj(U)*f-V*np.conj(f))/D
        f,U,V=F_J(x,S); D=abs(U)**2-abs(V)**2
        step=abs((np.conj(U)*f-V*np.conj(f))/D)
        ok=np.isfinite(x)&(step<1e-11*(1+abs(x))); x=x[ok]; D=D[ok]
    im=[];sg=[]
    for i in np.argsort(x.real):
        if not any(abs(x[i]-q)<1e-8 for q in im): im.append(x[i]); sg.append(np.sign(D[i]))
    return len(im),int(sum(s>0 for s in sg)),int(sum(s<0 for s in sg)),im
if __name__=="__main__":
    for f in sys.argv[1:]: print(f,recount(json.load(open(f)))[:3])
