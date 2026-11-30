from cf import c_pe, alpha, beta, Ep
from sympy import primerange
bad=0
for q in [p for p in primerange(5,400) if p%6==5]:
    D=q*q+q+1
    for b in range(2,26):
        if b%3==1: continue
        E=Ep(q,b); qb=q**b; C=c_pe(q,b)
        # residue of Z mod E: q^b Z = y E - 2D  => Z = -2D * q^{-b} mod E
        r=(-2*D*pow(qb,-1,E))%E
        if r==0: r=E
        exp_r={0:q-1,3:2}[b%6] if b%3==0 else {2:2*q,5:q*q-1,8:(q-1)**2,11:2}[b%12]
        if r!=exp_r: print("res mismatch",q,b,r,exp_r); bad+=1
        y0=(qb*r+2*D)//E
        if (qb*r+2*D)%E: print("y0 nonint",q,b); bad+=1
        # y0 should be least positive residue of 2*C^{-1} mod q^b
        lr=(2*pow(C,-1,qb))%qb
        if lr!=y0: print("y0 != least residue",q,b,y0,lr); bad+=1
        # parity of beta, sigma mod 3
        be=beta(q,b); sig=(qb-1)//(q-1)
        if be%2 != (b-(-(-b//3)))%2: print("beta parity",q,b); bad+=1
        if sig%3 != (1 if b%2==1 else 0): print("sigma mod3",q,b); bad+=1
        # excluded minimal Z values: j from Z
        if b%3==0:
            m=b//3; S=(q**(3*m)-1)//(q**3-1)
            if b%6==3:
                Zmin=2; jj=Zmin*S
                # (I): s A beta = j C + 2 alpha ; check s*A = (jC+2alpha)/beta is even (contradiction with A odd)
                num=jj*C+2*alpha(q,b)
                assert num%be==0
                if ((num//be)%2)!=0: print("b=3mod6 Z=2 gives odd sA?",q,b); bad+=1
        else:
            if b%12 in (11,2):
                Zmin = 2 if b%12==11 else 2*q
                num=Zmin*be-2*q
                if num%(q*q+1)==0:
                    jj=num//(q*q+1)
                    if jj%2==1 and jj>=1: print("parity exclusion fails",q,b,jj); bad+=1
print("bad",bad)
