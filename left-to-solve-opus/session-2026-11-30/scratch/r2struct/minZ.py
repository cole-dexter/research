from cf import c_pe, alpha, beta, Ep
from sympy import primerange
from fractions import Fraction
res={}
for q in [p for p in primerange(5,300) if p%6==5]:
    D=q*q+q+1
    for b in range(2,26):
        if b%3==1: continue
        E=Ep(q,b); qb=q**b; C=c_pe(q,b); al=alpha(q,b); be=beta(q,b); sig=(qb-1)//(q-1)
        r=(-2*D*pow(qb,-1,E))%E
        if r==0: r=E
        k=0
        while True:
            Z=r+k*E
            y=(qb*Z+2*D)//E           # x c(A)
            okk=True
            # j from (II): y*be = j q^b + 2 sig
            if (y*be-2*sig)%qb: okk=False
            else:
                jj=(y*be-2*sig)//qb
                sA=y-(2+jj*(q-1))     # s*A = x c(A) - F(A)
                if jj<1 or y%3!=0 or y%2==0 or sA%2==0 or sA<=0: okk=False
                # consistency with (I)
                elif sA*be != jj*C+2*al: okk=False
            if okk: break
            k+=1
        key=(b%12) if b%3!=0 else ('0mod6' if b%6==0 else '3mod6')
        ratio=Fraction(y,qb)
        res.setdefault((key,b),[]).append((q,k,float(ratio)))
for kk in sorted(res, key=lambda t:t[1]):
    v=res[kk]
    print(kk, "k values:",sorted(set(t[1] for t in v)), "min ratio xc(A)/q^b:", min(t[2] for t in v), "at q=",min(v,key=lambda t:t[2])[0])
