# Exhaustive check for omega=2, smaller prime p<P with exponent a>=3 (a≢1 mod 3, a<=AMAX),
# all odd X with 9<=X<=2p-1 (stronger than X≡3 mod 6), larger prime q via rigidity window
# q in (y/D-2, y/D+1) where y=X c(p^a), D=2p^a-X delta(p^a)  [valid for any exponent b>=2 of q]
import sys
from fractions import Fraction as Fr
from sympy import isprime, primerange
sys.path.insert(0,'.')
from base2 import c_pp
P=int(sys.argv[1]); AMAX=int(sys.argv[2])
hits=[]; ncand=0
for p in [p for p in primerange(5,P) if p%6==5]:
    for a in [a for a in range(3,AMAX+1) if a%3!=1]:
        u=p**a; cu=c_pp(p,a); du=u-cu
        for X in range(9,2*p,2):
            y=X*cu; D=2*u-X*du
            if D<=0: continue
            lo=Fr(y,D)-2; hi=Fr(y,D)+1
            for q in range(max(p+1,int(lo)),int(hi)+1):
                if not (lo<q<hi): continue
                if q%6!=5 or not isprime(q): continue
                # b: q^b < 1.25*X*u (k>=1), b>=2, b≢1 mod 3
                b=2
                while q**b < 2*X*u:
                    if b%3!=1:
                        ncand+=1
                        v=q**b; cv=c_pp(q,b)
                        if X*cu*cv==(X-2)*u*v+2: hits.append((p,a,q,b,X))
                    b+=1
print('P',P,'AMAX',AMAX,'candidates',ncand,'hits',hits)
