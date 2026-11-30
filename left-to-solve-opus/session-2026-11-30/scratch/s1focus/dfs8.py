# dfs8: dfs7 with (i) full iteration of in-list candidates for the last prime (no range refinement),
# (ii) a dedicated exact procedure 'beyond' for last primes larger than the precomputed list.
import sys, time, bisect
from fractions import Fraction as Fr
from math import prod
from sympy import isprime
import dfs7
from dfs7 import cpe, allowed_next
RANGE_INT=2000
def memo(f):
    box=[]
    def g():
        if not box: box.append(f())
        return box[0]
    return g
class Search(dfs7.Search):
    def P1(s,q,hi,EB):
        r2=1-1/q+1/(q*q)
        return s.gt(hi*r2,lambda: EB()[1]*Fr(q*q-q+1,q*q),s.tgt,lambda: s.tgtF)
    def P2(s,q,lo,qm,EB):
        T2=s.tgt+s.K/(s.N*qm*q*q)
        return s.gt(lo*(q*q/(q*q+q+1)),lambda: EB()[0]*Fr(q*q,q*q+q+1),T2,lambda: s.tgtF+Fr(s.K,s.N*qm*q*q))
    def window(s,ch,lo,hi,qm,EB,qstart):
        # least q>=qstart with P2 (exists when lo > T), least q>=qstart with P1 (capped at q2)
        a=qstart; b=qstart
        if not s.P2(b,lo,qm,EB):
            b=max(2*qstart,qstart+1)
            while not s.P2(b,lo,qm,EB): a=b; b*=2
            while a<b:
                m=(a+b)//2
                if s.P2(m,lo,qm,EB): b=m
                else: a=m+1
        q2=a
        a=qstart; b=q2
        while a<b:
            m=(a+b)//2
            if s.P1(m,hi,EB): b=m
            else: a=m+1
        return a,q2
    def last_window(s,ch,lo,hi,qm,frees,EB):
        EB=memo(EB)
        last=ch[-1][0]
        q1,q2=s.window(ch,lo,hi,qm,EB,last+1)
        if q1>=q2: return
        LM=s.ADM[-1]
        i1=bisect.bisect_left(s.ADM,q1); i2=bisect.bisect_left(s.ADM,min(q2,LM+1))
        for q in s.ADM[i1:i2]:
            ch2=ch+[(q,2,False)]
            if s.crossok_new(ch2,len(ch2)-1): s.dfs(ch2,0)
        if q2>LM+1:
            s.beyond(ch,max(q1,LM+1))
    def beyond(s,ch,qb):
        # all solutions whose last (largest) prime q satisfies q >= qb, A-box = ch
        s.nodes+=1; s.bnodes+=1
        if s.bnodes>s.bmax: raise RuntimeError('beyond budget')
        lo,hi,qm=s.float_bounds(ch)
        EB=memo(lambda: s.exact_bounds(ch))
        if not s.gt(hi,lambda:EB()[1],s.tgt,lambda:s.tgtF): return
        if s.P2(qb,lo,qm,EB): return            # every q >= qb impossible
        frees=[ii for ii,(p,t,fx) in enumerate(ch) if not fx]
        if not frees:
            s.pin_last_from(ch,qb); return
        q1,q2=s.window(ch,lo,hi,qm,EB,qb)
        if q1>=q2: return
        if q2-q1<=RANGE_INT:
            for q in range(q1,q2):
                if q%3==2 and isprime(q):
                    ch2=ch+[(q,2,False)]
                    if s.crossok_new(ch2,len(ch2)-1): s.dfs(ch2,0)
            return
        i=s.refine_idx(ch)
        p,t,fx=ch[i]
        ch2=ch[:]; ch2[i]=(p,t,True)
        if s.crossok_new(ch2,i): s.beyond(ch2,qb)
        ch3=ch[:]; ch3[i]=(p,allowed_next(p,t),False); s.beyond(ch3,qb)
    def pin_last_from(s,ch,qb):
        s.pins+=1
        A=prod(p**t for (p,t,fx) in ch); a=s.N*prod(cpe(p,t) for (p,t,fx) in ch)
        Dp=a-s.M*A
        if Dp<=0: return
        last=ch[-1][0]
        lo=a//Dp-2; hi=(a+s.K//last+1)//Dp+2
        if hi-lo>10**6: s.flags.append(('pin_range',ch[:],hi-lo)); return
        for q in range(max(lo,qb,last+1),hi+1):
            if q%3==2 and isprime(q):
                ch2=ch+[(q,2,False)]
                if s.crossok_new(ch2,len(ch2)-1): s.solve_one(ch2,len(ch2)-1)
    def __init__(s,*a,**k):
        super().__init__(*a,**k); s.bnodes=0; s.bmax=10**15
if __name__=='__main__':
    import pickle
    fl=pickle.load(open('w12_dfs4_flags.pkl','rb'))
    S=Search(3,1,2,12,True)
    LM=S.ADM[-1]
    res=[]
    lo_i=int(sys.argv[1]); hi_i=int(sys.argv[2]); budget=int(sys.argv[3])
    for idx in range(lo_i,min(hi_i,len(fl))):
        ch=fl[idx][1]
        S.bnodes=0; S.bmax=budget; n0=S.nodes; S.maxnodes=S.nodes+budget; t=time.time()
        try:
            S.beyond(ch,LM+1); st='ok'
        except RuntimeError as e: st='BUDGET:'+str(e)
        print(idx,st,'nodes',S.nodes-n0,'bnodes',S.bnodes,'time',round(time.time()-t,1),'sols',S.sols,'flags',len(S.flags),flush=True)
