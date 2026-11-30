# Lehmer-type exhaustive search: N*c(Q) = M*Q + K  (K>0), Q squarefull, primes = 2 mod 3,
# odd primes with exponent != 1 mod 3, 2 (if present) with exponent = 1 mod 3, >=4; omega(Q)=W.
import sys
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
def rpe(p,e): return Fr(cpe(p,e),p**e)
def rho(p): return Fr(p*p,p*p+p+1)
class Search:
    def __init__(s,N,M,K,W,even,LIM=10**6,cross=True,maxnodes=10**9):
        s.N,s.M,s.K,s.W,s.even=N,M,K,W,even
        s.ADM=[p for p in primerange(2,LIM) if p%3==2]
        if not even: s.ADM=s.ADM[1:]
        s.IDX={p:i for i,p in enumerate(s.ADM)}
        s.tgt=Fr(M,N); s.cross=cross
        s.nodes=0;s.leaves=0;s.flags=[];s.sols=[];s.maxnodes=maxnodes
        s.rp={}
    def r(s,p,t):
        k=(p,t)
        if k not in s.rp: s.rp[k]=rpe(p,t)
        return s.rp[k]
    def bounds(s,ch):
        lo=Fr(1);hi=Fr(1);qm=1
        for (p,t,fx) in ch:
            r=s.r(p,t); hi*=r; qm*=p**t
            lo*= r if fx else rho(p)
        return lo,hi,qm
    def crossok(s,ch):
        if not s.cross: return True
        ps=[p for (p,t,fx) in ch]
        for (p,t,fx) in ch:
            if fx:
                c=cpe(p,t)
                for l in ps:
                    if l!=2 and c%l==0: return False
        return True
    def refine(s,ch):
        best=None;br=None
        for i,(p,t,fx) in enumerate(ch):
            if not fx:
                ratio=s.r(p,t)/rho(p)
                if br is None or ratio>br: br=ratio;best=i
        return best
    def run(s):
        first=s.ADM[0]
        # first prime: iterate over all possible smallest primes
        k=0
        while True:
            q=s.ADM[k]
            nxt=s.ADM[k+1:k+s.W]
            lrest=prod((rho(x) for x in nxt),start=Fr(1)); qrest=prod(x*x for x in nxt)
            T=s.tgt+Fr(s.K,s.N*q*q*qrest)
            if rho(q)*lrest>T: break
            s.dfs([(q,4 if q==2 else 2,False)],s.W-1)
            k+=1
            if s.even: break   # Q even: smallest prime is 2
        return s
    def dfs(s,ch,krem):
        s.nodes+=1
        if s.nodes>s.maxnodes: raise RuntimeError('node limit')
        if not s.crossok(ch): return
        lo,hi,qm=s.bounds(ch)
        if hi<=s.tgt: return
        last=ch[-1][0]
        if krem==0:
            T=s.tgt+Fr(s.K,s.N*qm)
            if lo>T: return
            i=s.refine(ch)
            if i is None:
                s.leaves+=1
                Q=prod(p**t for (p,t,fx) in ch); c=prod(cpe(p,t) for (p,t,fx) in ch)
                if s.N*c==s.M*Q+s.K: s.sols.append([(p,t) for (p,t,fx) in ch])
                return
            p,t,fx=ch[i]
            ch2=ch[:]; ch2[i]=(p,t,True); s.dfs(ch2,0)
            ch3=ch[:]; ch3[i]=(p,allowed_next(p,t),False); s.dfs(ch3,0)
            return
        j=s.IDX[last]
        nxt=s.ADM[j+1:j+1+krem]
        lrest=prod((rho(q) for q in nxt),start=Fr(1)); qrest=prod(q*q for q in nxt)
        T=s.tgt+Fr(s.K,s.N*qm*qrest)
        if lo*lrest>T: return
        if not lo>T:
            i=s.refine(ch)
            if i is None:
                s.flags.append(('exact_near_target',ch[:],krem)); return
            p,t,fx=ch[i]
            ch2=ch[:]; ch2[i]=(p,t,True); s.dfs(ch2,krem)
            ch3=ch[:]; ch3[i]=(p,allowed_next(p,t),False); s.dfs(ch3,krem)
            return
        k=j+1
        while True:
            if k+krem>len(s.ADM): s.flags.append(('prime_limit',ch[:],krem)); return
            q=s.ADM[k]
            nxt=s.ADM[k+1:k+krem]
            lrest=prod((rho(x) for x in nxt),start=Fr(1)); qrest=prod(x*x for x in nxt)
            T=s.tgt+Fr(s.K,s.N*qm*q*q*qrest)
            if lo*rho(q)*lrest>T: break
            s.dfs(ch+[(q,2,False)],krem-1)
            k+=1
if __name__=='__main__':
    W=int(sys.argv[1]); even=sys.argv[2]=='even'
    S=Search(3,1,2,W,even,LIM=int(sys.argv[3]) if len(sys.argv)>3 else 10**6).run()
    print('W=',W,even,'nodes',S.nodes,'leaves',S.leaves,'flags',len(S.flags),'sols',S.sols)
    for f in S.flags[:20]: print(f)
