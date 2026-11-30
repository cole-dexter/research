# Lehmer-type exhaustive search, version 6.
# Equation: N c(Q) = M Q + K (K>0); Q squarefull, primes = 2 mod 3; odd primes exponent != 1 mod 3;
# prime 2 (if present) exponent = 1 mod 3, >= 4.  omega(Q) = W.
# Pruning: interval bounds on r(Q)=c(Q)/Q (float with margin, exact Fraction fallback); cross-divisibility;
# exact solvers for the last one/two free exponents; pinning of the last prime when everything else fixed;
# refinement when the candidate range of the next prime is too long.
import sys, time, bisect
from fractions import Fraction as Fr
from sympy import primerange, isprime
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
def classes(p): return [(1,p*p+p)] if p==2 else [(2,p*p+1),(0,p+1)]
MARG=1e-11
RANGE_MAX=3000
RANGE_INT=3000
RANGE_INT_HARD=5*10**6
class Search:
    def __init__(s,N,M,K,W,even,LIM=2*10**6,cross=True,maxnodes=10**12,verbose=False):
        s.N,s.M,s.K,s.W,s.even=N,M,K,W,even
        s.ADM=[p for p in primerange(2,LIM) if p%3==2]
        if not even: s.ADM=s.ADM[1:]
        s.IDX={p:i for i,p in enumerate(s.ADM)}
        s.tgtF=Fr(M,N); s.tgt=M/N; s.cross=cross
        s.r2F=[(1-1/p+1/(p*p)) if p!=2 else 0.625 for p in s.ADM]
        s.nodes=0;s.leaves=0;s.flags=[];s.sols=[];s.maxnodes=maxnodes;s.exact=0;s.pins=0
        s.verbose=verbose; s.t0=time.time(); s.rc={}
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
    def float_bounds(s,ch):
        lo=1.0;hi=1.0;qm=1
        for (p,t,fx) in ch:
            r=s.rF(p,t)[0]; hi*=r; qm*=p**t
            lo*= r if fx else p*p/(p*p+p+1)
        return lo,hi,qm
    def crossok_new(s,ch,i):
        if not s.cross: return True
        p,t,fx=ch[i]
        if fx:
            c=cpe(p,t)
            for (l,_,_) in ch:
                if l!=2 and c%l==0: return False
        if p!=2:
            for (l,u,f2) in ch:
                if f2 and l!=p and cpe(l,u)%p==0: return False
        return True
    def gt(s,a_f,fex,thr_f,tex):
        if a_f>thr_f*(1+MARG): return True
        if a_f<thr_f*(1-MARG): return False
        s.exact+=1
        return fex()>tex()
    def refine_idx(s,ch):
        best=None;br=None
        for i,(p,t,fx) in enumerate(ch):
            if not fx:
                ratio=s.rF(p,t)[0]*(p*p+p+1)/(p*p)
                if br is None or ratio>br: br=ratio;best=i
        return best
    def split(s,ch,i,krem):
        p,t,fx=ch[i]
        ch2=ch[:]; ch2[i]=(p,t,True)
        if s.crossok_new(ch2,i): s.dfs(ch2,krem)
        ch3=ch[:]; ch3[i]=(p,allowed_next(p,t),False); s.dfs(ch3,krem)
    def record(s,ch):
        Q=prod(p**t for (p,t,fx) in ch); c=prod(cpe(p,t) for (p,t,fx) in ch)
        if s.N*c==s.M*Q+s.K:
            s.sols.append(sorted((p,t) for (p,t,fx) in ch)); print('SOL',ch,flush=True)
    def solve_one(s,ch,i):
        s.leaves+=1
        p,t,fx=ch[i]
        A=1;cA=1
        for j,(l,u,f) in enumerate(ch):
            if j!=i: A*=l**u; cA*=cpe(l,u)
        D=p*p+p+1
        den=s.N*cA*p*p-D*s.M*A
        for (cls,E) in classes(p):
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
            if s.crossok_new(ch2,i): s.record(ch2)
    def solve_two(s,ch,i,j):
        p,tp,_=ch[i]; q,tq,_=ch[j]
        A=1;cA=1
        for k,(l,u,f) in enumerate(ch):
            if k!=i and k!=j: A*=l**u; cA*=cpe(l,u)
        Dp=p*p+p+1; Dq=q*q+q+1
        a=s.N*cA
        alpha=a*p*p*q*q-Dp*Dq*s.M*A
        if alpha==0: return False
        Xmax=0
        for (cp,Ep) in classes(p):
            for (cq,Eq) in classes(q):
                beta=a*p*p*Eq; gamma=a*q*q*Ep; delta=a*Ep*Eq-Dp*Dq*s.K
                if delta<=0: return False
                if alpha>0: continue
                al=-alpha
                Delta=beta*gamma+al*delta
                Xmax=max(Xmax,(Delta+gamma)//al)
        s.leaves+=1
        e=tp
        while p**e<=Xmax:
            ch2=ch[:]; ch2[i]=(p,e,True)
            if s.crossok_new(ch2,i): s.solve_one(ch2,j)
            e=allowed_next(p,e)
        return True
    def pin_last(s,ch):
        # all of ch fixed, exactly one prime q (> last) remains.  (a - M A) q^f = a*delta(q^f) + K, a = N c(A)
        s.pins+=1
        A=prod(p**t for (p,t,fx) in ch); a=s.N*prod(cpe(p,t) for (p,t,fx) in ch)
        Dp=a-s.M*A
        if Dp<=0: return
        last=ch[-1][0]
        lo=a//Dp-2; hi=(a+s.K//last+1)//Dp+2
        if hi-lo>10**6: s.flags.append(('pin_range',ch[:],hi-lo)); return
        for q in range(max(lo,last+1),hi+1):
            if q%3==2 and isprime(q) and (q!=2):
                ch2=ch+[(q,2,False)]
                if s.crossok_new(ch2,len(ch2)-1): s.solve_one(ch2,len(ch2)-1)
    def last_window(s,ch,lo,hi,qm,frees,EB):
        # exactly one prime q > last remains (krem==1) and lo > T is known.
        last=ch[-1][0]
        def P1(q):   # hi*r(q^2) > tgt   (else child pruned); monotone increasing in q
            r2=1-1/q+1/(q*q)
            return s.gt(hi*r2,lambda: EB()[1]*Fr(q*q-q+1,q*q),s.tgt,lambda: s.tgtF)
        def P2(q):   # lo*rho(q) > tgt + K/(N qm q^2)   (then q and all larger are impossible)
            T2=s.tgt+s.K/(s.N*qm*q*q)
            return s.gt(lo*(q*q/(q*q+q+1)),lambda: EB()[0]*Fr(q*q,q*q+q+1),T2,lambda: s.tgtF+Fr(s.K,s.N*qm*q*q))
        # q2 = least q > last with P2 true (exists since lo > T)
        a=last+1; b=last+2
        while not P2(b): a=b; b*=2
        while a<b:
            m=(a+b)//2
            if P2(m): b=m
            else: a=m+1
        q2=a
        # q1 = least q > last with P1 true (P1 false for all q<q1); if none below q2, nothing to do
        a=last+1; b=q2
        while a<b:
            m=(a+b)//2
            if P1(m): b=m
            else: a=m+1
        q1=a
        if q1>=q2: return
        if q2<=s.ADM[-1]:
            i1=bisect.bisect_left(s.ADM,q1); i2=bisect.bisect_left(s.ADM,q2)
            if i2-i1>RANGE_MAX and frees:
                s.split(ch,s.refine_idx(ch),1); return
            cands=s.ADM[i1:i2]
        else:
            if q2-q1>RANGE_INT and frees:
                s.split(ch,s.refine_idx(ch),1); return
            if q2-q1>RANGE_INT_HARD: s.flags.append(('last_window',ch[:],q1,q2)); return
            cands=(q for q in range(q1,q2) if q%3==2 and isprime(q))
        for q in cands:
            ch2=ch+[(q,2,False)]
            if s.crossok_new(ch2,len(ch2)-1): s.dfs(ch2,0)
    def run(s):
        if s.even:
            s.dfs([(2,4,False)],s.W-1)
        else:
            k=0
            while True:
                q=s.ADM[k]
                nxt=s.ADM[k:k+s.W]
                lr=prod((x*x/(x*x+x+1) for x in nxt),start=1.0)
                if lr>s.tgt*(1+MARG): break
                s.dfs([(q,2,False)],s.W-1)
                k+=1
        return s
    def dfs(s,ch,krem):
        s.nodes+=1
        if s.verbose and s.nodes%1000000==0:
            print('nodes',s.nodes,'time',round(time.time()-s.t0),[(p,t,int(f)) for p,t,f in ch][:8],flush=True)
        if s.nodes>s.maxnodes: raise RuntimeError('node limit')
        lo,hi,qm=s.float_bounds(ch)
        EB=lambda: s.exact_bounds(ch)
        if not s.gt(hi,lambda:EB()[1],s.tgt,lambda:s.tgtF): return          # r(Q) <= hi <= M/N : impossible
        last=ch[-1][0]
        if krem==0:
            Tf=s.tgt+s.K/(s.N*qm); TF=lambda: s.tgtF+Fr(s.K,s.N*qm)
            if s.gt(lo,lambda:EB()[0],Tf,TF): return                         # r(Q) > lo > T >= r(Q)
            frees=[ii for ii,(p,t,fx) in enumerate(ch) if not fx]
            if not frees:
                s.leaves+=1; s.record(ch); return
            if len(frees)==1: s.solve_one(ch,frees[0]); return
            if len(frees)==2 and s.solve_two(ch,frees[0],frees[1]): return
            s.split(ch,s.refine_idx(ch),0); return
        j=s.IDX[last]
        nxt=s.ADM[j+1:j+1+krem]
        lrest=prod((x*x/(x*x+x+1) for x in nxt),start=1.0); qrest=prod(x*x for x in nxt)
        Tf=s.tgt+s.K/(s.N*qm*qrest); TF=lambda: s.tgtF+Fr(s.K,s.N*qm*qrest)
        LRF=lambda: prod((Fr(x*x,x*x+x+1) for x in nxt),start=Fr(1))
        if s.gt(lo*lrest,lambda:EB()[0]*LRF(),Tf,TF): return
        frees=[ii for ii,(p,t,fx) in enumerate(ch) if not fx]
        if krem==1 and not frees:
            s.pin_last(ch); return
        if not s.gt(lo,lambda:EB()[0],Tf,TF):
            if not frees: s.flags.append(('exact_near_target',ch[:],krem)); return
            s.split(ch,s.refine_idx(ch),krem); return
        if krem==1:
            s.last_window(ch,lo,hi,qm,frees,EB); return
        # candidate next primes: k in [kstart, kend)
        need=s.tgt/hi*(1-MARG)
        a_,b_=j+1,len(s.ADM)
        while a_<b_:
            mid=(a_+b_)//2
            if s.r2F[mid]>need: b_=mid
            else: a_=mid+1
        kstart=a_
        def brk(k):
            q=s.ADM[k]; nx=s.ADM[k+1:k+krem]
            if len(nx)<krem-1: return True
            lr=prod((x*x/(x*x+x+1) for x in nx),start=1.0); qr=prod(x*x for x in nx)
            T2=s.tgt+s.K/(s.N*qm*q*q*qr)
            return s.gt(lo*(q*q/(q*q+q+1))*lr,
                        lambda: EB()[0]*Fr(q*q,q*q+q+1)*prod((Fr(x*x,x*x+x+1) for x in nx),start=Fr(1)),
                        T2, lambda: s.tgtF+Fr(s.K,s.N*qm*q*q*qr))
        # find kend = first k>=kstart with brk(k) True (monotone); limited to list length
        last_idx=len(s.ADM)-krem
        if kstart>last_idx or not brk(last_idx):
            # candidate range runs past the prime list (krem>=2): record as unresolved
            s.flags.append(('prime_limit',ch[:],krem)); return
        a_,b_=kstart,last_idx
        while a_<b_:
            mid=(a_+b_)//2
            if brk(mid): b_=mid
            else: a_=mid+1
        kend=a_
        for k in range(kstart,kend):
            q=s.ADM[k]
            ch2=ch+[(q,2,False)]
            if s.crossok_new(ch2,len(ch2)-1): s.dfs(ch2,krem-1)
if __name__=='__main__':
    W=int(sys.argv[1]); even=sys.argv[2]=='even'
    t=time.time()
    S=Search(3,1,2,W,even,verbose=True).run()
    print('W=',W,even,'nodes',S.nodes,'leaves',S.leaves,'pins',S.pins,'exactcmp',S.exact,'flags',len(S.flags),'sols',S.sols,'time',round(time.time()-t,1),flush=True)
    for f in S.flags[:10]: print(f)
