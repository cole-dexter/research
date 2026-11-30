# dfs4 + exact two-free-exponent solver at krem==0 (s-general N,M,K version restricted to N=3,M=1? no: general)
import sys,time
from math import prod
import dfs4
from dfs4 import cpe, allowed_next
class Search(dfs4.Search):
    def classes(s,p):
        return [(1,p*p+p)] if p==2 else [(2,p*p+1),(0,p+1)]
    def solve_two(s,ch,i,j):
        # all fixed except ch[i]=(p,tp), ch[j]=(q,tq).  N c(A) c(p^e) c(q^f) = M A p^e q^f + K
        p,tp,_=ch[i]; q,tq,_=ch[j]
        A=1;cA=1
        for k,(l,u,f) in enumerate(ch):
            if k!=i and k!=j: A*=l**u; cA*=cpe(l,u)
        Dp=p*p+p+1; Dq=q*q+q+1
        a=s.N*cA
        alpha=a*p*p*q*q-Dp*Dq*s.M*A
        Xmax=0
        for (cp,Ep) in s.classes(p):
            for (cq,Eq) in s.classes(q):
                beta=a*p*p*Eq; gamma=a*q*q*Ep; delta=a*Ep*Eq-Dp*Dq*s.K
                if delta<=0 or alpha==0: return False   # fall back to refinement
                if alpha>0: continue   # no positive solutions: alpha XY = -(beta X+gamma Y+delta) <0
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
    def dfs(s,ch,krem):
        if krem==0:
            frees=[ii for ii,(p,t,fx) in enumerate(ch) if not fx]
            if len(frees)==2:
                s.nodes+=1
                # still apply the cheap interval prunes first
                lo,hi,qm=s.exact_bounds(ch)
                from fractions import Fraction as Fr
                if hi<=s.tgtF: return
                if lo>s.tgtF+Fr(s.K,s.N*qm): return
                if s.solve_two(ch,frees[0],frees[1]): return
        return super().dfs(ch,krem)
if __name__=='__main__':
    W=int(sys.argv[1]); even=sys.argv[2]=='even'
    t=time.time()
    S=Search(3,1,2,W,even,verbose=True).run()
    print('W=',W,even,'nodes',S.nodes,'leaves',S.leaves,'exactcmp',S.exact,'flags',len(S.flags),'sols',S.sols,'time',round(time.time()-t,1),flush=True)
