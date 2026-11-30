# Faster Lehmer-type exhaustive search for N c(Q) = M Q + K (K>0).
# Float pruning with safety margin; exact Fraction fallback when ambiguous; exact check at leaves.
import sys, time, bisect
from fractions import Fraction as Fr
from sympy import primerange
from math import prod
sys.setrecursionlimit(100000)
def cpe(p,e):
    s=1;i=0
    while 3*i<e:
        k=e-3*i; s+=p**k-p**(k-1); i+=1
    return s
def allowed_next(p,t):
    if p==2: return t+3
    t+=1
    if t%3==1: t+=1
    return t
MARG=1e-11
class Search:
    def __init__(s,N,M,K,W,even,LIM=2*10**6,cross=True,maxnodes=10**12,verbose=False):
        s.N,s.M,s.K,s.W,s.even=N,M,K,W,even
        s.ADM=[p for p in primerange(2,LIM) if p%3==2]
        if not even: s.ADM=s.ADM[1:]
        s.IDX={p:i for i,p in enumerate(s.ADM)}
        s.tgtF=Fr(M,N); s.tgt=M/N; s.cross=cross
        s.rhoF=[p*p/(p*p+p+1) for p in s.ADM]
        s.r2F=[ (1-1/p+1/(p*p)) if p!=2 else 0.625 for p in s.ADM]
        # prefix of log? use cumulative products over windows computed on the fly
        s.nodes=0;s.leaves=0;s.flags=[];s.sols=[];s.maxnodes=maxnodes;s.exact=0
        s.verbose=verbose; s.t0=time.time()
        s.rc={}
    def rF(s,p,t):
        k=(p,t)
        if k not in s.rc: s.rc[k]=(cpe(p,t)/p**t, Fr(cpe(p,t),p**t))
        return s.rc[k]
    def exact_bounds(s,ch):
        lo=Fr(1);hi=Fr(1);qm=1
        for (p,t,fx) in ch:
            r=s.rF(p,t)[1]; hi*=r; qm*=p**t
            lo*= r if fx else Fr(p*p,p*p+p+1)
        return lo,hi,qm
    def crossok_new(s,ch,newidx):
        # check pairs involving element newidx (newly fixed or newly added)
        if not s.cross: return True
        p,t,fx=ch[newidx]
        if fx:
            c=cpe(p,t)
            for (l,_,_) in ch:
                if l!=2 and c%l==0: return False
        if p!=2:
            for (l,u,f2) in ch:
                if f2 and l!=p and cpe(l,u)%p==0: return False
        return True
    def refine(s,ch):
        best=None;br=None
        for i,(p,t,fx) in enumerate(ch):
            if not fx:
                ratio=s.rF(p,t)[0]*(p*p+p+1)/(p*p)
                if br is None or ratio>br: br=ratio;best=i
        return best
    def solve_one(s,ch,i):
        # all exponents fixed except ch[i]=(p,t,free): solve N c(A) c(p^e) = M A p^e + K exactly
        s.leaves+=1
        p,t,fx=ch[i]
        A=1;cA=1
        for j,(l,u,f) in enumerate(ch):
            if j!=i: A*=l**u; cA*=cpe(l,u)
        D=p*p+p+1
        classes=[(1,p*p+p)] if p==2 else [(2,p*p+1),(0,p+1)]
        den=s.N*cA*p*p-D*s.M*A
        for (cls,E) in classes:
            num=D*s.K-s.N*cA*E
            if den==0:
                if num==0: s.flags.append(('den0',ch[:]))
                continue
            if num%den: continue
            X=num//den
            if X<p**t: continue
            e=0
            while X%p==0: X//=p; e+=1
            if X!=1 or e%3!=cls or e<t: continue
            ch2=ch[:]; ch2[i]=(p,e,True)
            if not s.crossok_new(ch2,i): continue
            Q=prod(l**u for (l,u,f) in ch2); c=prod(cpe(l,u) for (l,u,f) in ch2)
            if s.N*c==s.M*Q+s.K: s.sols.append([(l,u) for (l,u,f) in ch2]); print('SOL',ch2,flush=True)
    def run(s):
        k=0
        while True:
            q=s.ADM[k]
            ch=[(q,4 if q==2 else 2,False)]
            # bound check for start
            nxt=s.ADM[k+1:k+s.W]
            lr=prod((x*x/(x*x+x+1) for x in nxt),start=1.0)*(q*q/(q*q+q+1))
            if lr> s.tgt*(1+MARG) and not s.even: break
            s.dfs(ch,s.W-1)
            k+=1
            if s.even: break
        return s
    def cmp_gt(s,a_f,fexact,thr_f,texact):
        # decide a > thr robustly; a_f,thr_f floats; fexact/texact callables giving Fractions
        if a_f>thr_f*(1+MARG): return True
        if a_f<thr_f*(1-MARG): return False
        s.exact+=1
        return fexact()>texact()
    def dfs(s,ch,krem):
        s.nodes+=1
        if s.verbose and s.nodes%200000==0:
            print('nodes',s.nodes,'time',round(time.time()-s.t0),'depth',len(ch),[(p,t,int(f)) for p,t,f in ch][:8],flush=True)
        if s.nodes>s.maxnodes: raise RuntimeError('node limit')
        lo=1.0;hi=1.0;qm=1
        for (p,t,fx) in ch:
            r=s.rF(p,t)[0]; hi*=r; qm*=p**t
            lo*= r if fx else p*p/(p*p+p+1)
        EB=lambda: s.exact_bounds(ch)
        # prune 1: hi <= tgt
        if not s.cmp_gt(hi,lambda:EB()[1],s.tgt,lambda:s.tgtF): return
        last=ch[-1][0]
        if krem==0:
            Tf=s.tgt+s.K/(s.N*qm)
            TF=lambda: s.tgtF+Fr(s.K,s.N*qm)
            if s.cmp_gt(lo,lambda:EB()[0],Tf,TF): return
            frees=[ii for ii,(p,t,fx) in enumerate(ch) if not fx]
            if len(frees)==1:
                s.solve_one(ch,frees[0]); return
            i=s.refine(ch)
            if i is None:
                s.leaves+=1
                Q=prod(p**t for (p,t,fx) in ch); c=prod(cpe(p,t) for (p,t,fx) in ch)
                if s.N*c==s.M*Q+s.K: s.sols.append([(p,t) for (p,t,fx) in ch]); print('SOL',ch,flush=True)
                return
            p,t,fx=ch[i]
            ch2=ch[:]; ch2[i]=(p,t,True)
            if s.crossok_new(ch2,i): s.dfs(ch2,0)
            ch3=ch[:]; ch3[i]=(p,allowed_next(p,t),False); s.dfs(ch3,0)
            return
        j=s.IDX[last]
        nxt=s.ADM[j+1:j+1+krem]
        lrest=prod((x*x/(x*x+x+1) for x in nxt),start=1.0); qrest=prod(x*x for x in nxt)
        Tf=s.tgt+s.K/(s.N*qm*qrest)
        TF=lambda: s.tgtF+Fr(s.K,s.N*qm*qrest)
        LRF=lambda: prod((Fr(x*x,x*x+x+1) for x in nxt),start=Fr(1))
        if s.cmp_gt(lo*lrest,lambda:EB()[0]*LRF(),Tf,TF): return
        if not s.cmp_gt(lo,lambda:EB()[0],Tf,TF):
            i=s.refine(ch)
            if i is None:
                s.flags.append(('exact_near_target',ch[:],krem)); return
            p,t,fx=ch[i]
            ch2=ch[:]; ch2[i]=(p,t,True)
            if s.crossok_new(ch2,i): s.dfs(ch2,krem)
            ch3=ch[:]; ch3[i]=(p,allowed_next(p,t),False); s.dfs(ch3,krem)
            return
        # skip q with hi*r(q^2) <= tgt  (r(q^2)=1-1/q+1/q^2 increasing): need r(q^2) > tgt/hi (float with margin)
        need=s.tgt/hi*(1-MARG)
        k=j+1
        # binary search smallest k with r2F[k]>need
        lo_k=j+1; hi_k=len(s.ADM)
        while lo_k<hi_k:
            mid=(lo_k+hi_k)//2
            if s.r2F[mid]>need: hi_k=mid
            else: lo_k=mid+1
        k=lo_k
        while True:
            if k+krem>len(s.ADM): s.flags.append(('prime_limit',ch[:],krem)); return
            q=s.ADM[k]
            nxt=s.ADM[k+1:k+krem]
            lr=prod((x*x/(x*x+x+1) for x in nxt),start=1.0); qr=prod(x*x for x in nxt)
            T2=s.tgt+s.K/(s.N*qm*q*q*qr)
            rq=q*q/(q*q+q+1)
            T2F=lambda: s.tgtF+Fr(s.K,s.N*qm*q*q*qr)
            if s.cmp_gt(lo*rq*lr,lambda:EB()[0]*Fr(q*q,q*q+q+1)*prod((Fr(x*x,x*x+x+1) for x in nxt),start=Fr(1)),T2,T2F): break
            ch2=ch+[(q,2,False)]
            if s.crossok_new(ch2,len(ch2)-1): s.dfs(ch2,krem-1)
            k+=1
if __name__=='__main__':
    W=int(sys.argv[1]); even=sys.argv[2]=='even'
    t=time.time()
    S=Search(3,1,2,W,even,verbose=True).run()
    print('W=',W,even,'nodes',S.nodes,'leaves',S.leaves,'exactcmp',S.exact,'flags',len(S.flags),'sols',S.sols,'time',round(time.time()-t,1),flush=True)
    for f in S.flags[:20]: print(f)
