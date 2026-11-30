from cf import c_pe
import sys
B=int(sys.argv[1])
pats=[(a,b) for a in (2,3,5,6) for b in (2,3,5,6)]
for (a,b) in pats:
    res=[]
    for p in range(2,B):
        Cp=c_pe(p,a); pa=p**a
        for q in range(p+1, B if b>=3 else B*B):
            if q>p**3+5 and (a,b)!=(2,2): break
            Cq=c_pe(q,b); qb=q**b
            Q=pa*qb; c=Cp*Cq; d=Q-c
            if d>0 and (2*(c-1))%d==0:
                res.append((p,q,2*(c-1)//d))
    print((a,b),res[:30],len(res))
