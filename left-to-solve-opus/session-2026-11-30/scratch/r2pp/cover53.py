import pickle, sympy as sp
from fractions import Fraction as Fr
p_,q_=sp.symbols('p q')
D=pickle.load(open('j53.pkl','rb'))
f={k:sp.lambdify((p_,q_),v,'math') for k,v in D.items()}
# exact evaluation with python ints
def ev(name,p,q):
    return sp.Poly(D[name],p_,q_)
polys={k:sp.Poly(v,p_,q_) for k,v in D.items()}
def val(name,p,q):
    P=polys[name]
    return sum(c*p**i*q**j for (i,j),c in zip(P.monoms(),P.coeffs()))
def invs(p,q):
    d=val('d',p,q)
    H=Fr(val('NH',p,q),d)
    J3=Fr(val('NJ3',p,q),d*d)
    J1=Fr(val('NJ1',p,q),d**3)
    w=Fr(val('Nw',p,q),d); v=Fr(val('Nv',p,q),d); k=Fr(val('Nk',p,q),d)
    return k,v,w,H,J3,J1
import math
for p in [101,1009,10007,100003,1000003]:
    lo=int((2.5*p**4)**(1/3)); hi=int(1.26*p*p)
    worst=None
    t=math.log(lo)/math.log(p)
    bad=[]
    qq=lo
    while qq<hi:
        k,v,w,H,J3,J1=invs(p,qq)
        cov = (abs(J3)<2) or (abs(H)<2) or (abs(J1)<1)
        if not cov: bad.append((qq, float(math.log(qq)/math.log(p)), float(w), float(H), float(J3), float(J1)))
        qq=int(qq*1.01)+1
    print(p, 'range theta',round(math.log(lo)/math.log(p),3),round(math.log(hi)/math.log(p),3),'uncovered samples',len(bad), bad[:3], bad[-3:] if bad else '')
