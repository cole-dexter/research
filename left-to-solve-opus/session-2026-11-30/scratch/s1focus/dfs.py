# Lehmer-type exhaustive search for s=1: 3c(Q)=Q+2, Q even, omega(Q)=W.
# Exact rational pruning (Fractions); exponents handled as specs: fixed t, or free ">= t".
import sys
from fractions import Fraction as Fr
from sympy import primerange
from math import prod
sys.setrecursionlimit(10000)
LIM=int(sys.argv[2]) if len(sys.argv)>2 else 10**6
ADM=[p for p in primerange(2,LIM) if p%3==2]
IDX={p:i for i,p in enumerate(ADM)}
def cpe(p,e):
    s=1;i=0
    while 3*i<e:
        k=e-3*i; s+=p**k-p**(k-1); i+=1
    return s
def allowed_next(p,t):
    # next allowed exponent after t
    if p==2: return t+3
    t+=1
    if t%3==1: t+=1
    return t
def rpe(p,e): return Fr(cpe(p,e),p**e)
def rho(p): return Fr(p*p,p*p+p+1)
THIRD=Fr(1,3)
stats={'nodes':0,'leaves':0,'flag':[]}
sols=[]
def bounds(ch):
    lo=Fr(1);hi=Fr(1);qm=1
    for (p,t,fx) in ch:
        r=rpe(p,t); hi*=r; qm*=p**t
        lo*= r if fx else rho(p)
    return lo,hi,qm
def crossok(ch):
    # ell | Q (any chosen odd prime) must not divide c(p^e) for fixed p^e
    ps=[p for (p,t,fx) in ch]
    for (p,t,fx) in ch:
        if fx:
            c=cpe(p,t)
            for l in ps:
                if l!=2 and c%l==0: return False
    return True
def refine(ch):
    # choose free exponent with largest hi/lo ratio
    best=None;br=None
    for i,(p,t,fx) in enumerate(ch):
        if not fx:
            ratio=rpe(p,t)/rho(p)
            if br is None or ratio>br: br=ratio;best=i
    return best
def dfs(ch,krem):
    stats['nodes']+=1
    if not crossok(ch): return
    lo,hi,qm=bounds(ch)
    if hi<=THIRD: return
    last=ch[-1][0]
    if krem==0:
        T=THIRD+Fr(2,3*qm)
        if lo>T: return
        i=refine(ch)
        if i is None:
            stats['leaves']+=1
            Q=prod(p**t for (p,t,fx) in ch); c=prod(cpe(p,t) for (p,t,fx) in ch)
            if 3*c==Q+2: sols.append(ch[:]); print('SOLUTION',ch,flush=True)
            return
        p,t,fx=ch[i]
        ch2=ch[:]; ch2[i]=(p,t,True); dfs(ch2,0)
        ch3=ch[:]; ch3[i]=(p,allowed_next(p,t),False); dfs(ch3,0)
        return
    j=IDX[last]
    nxt=ADM[j+1:j+1+krem]
    lrest=prod((rho(q) for q in nxt),start=Fr(1)); qrest=prod(q*q for q in nxt)
    T=THIRD+Fr(2,3*qm*qrest)
    if lo*lrest>T: return
    if not lo>T:
        i=refine(ch)
        if i is None:
            stats['flag'].append(('exact_near_third',ch[:],krem)); return
        p,t,fx=ch[i]
        ch2=ch[:]; ch2[i]=(p,t,True); dfs(ch2,krem)
        ch3=ch[:]; ch3[i]=(p,allowed_next(p,t),False); dfs(ch3,krem)
        return
    # add next prime q, iterate increasing until lower-bound prune
    k=j+1
    while True:
        if k+krem>len(ADM): stats['flag'].append(('prime_limit',ch[:],krem)); return
        q=ADM[k]
        nxt=ADM[k+1:k+krem]
        lrest=prod((rho(x) for x in nxt),start=Fr(1)); qrest=prod(x*x for x in nxt)
        T=THIRD+Fr(2,3*qm*q*q*qrest)
        if lo*rho(q)*lrest>T: break
        dfs(ch+[(q,4 if q==2 else 2,False)],krem-1)
        k+=1
W=int(sys.argv[1])
dfs([(2,4,False)],W-1)
print('W=',W,'nodes',stats['nodes'],'leaves',stats['leaves'],'flags',len(stats['flag']),'sols',len(sols))
for f in stats['flag'][:20]: print(f)
