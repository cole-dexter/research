from sympy import symbols, div, expand, Poly
from fractions import Fraction
from cf import c_pe, Ep
from sympy import primerange
q=symbols('q')
def rpoly(b):
    if b%3==0: return 2 if b%6==3 else q-1
    return {2:2*q,5:q*q-1,8:(q-1)**2,11:2}[b%12]
def Epoly(b): return q+1 if b%3==0 else q*q+1
D=q*q+q+1
tab={}
for b in range(2,40):
    if b%3==1: continue
    num=expand(q**b*rpoly(b)+2*D); quo,rem=div(Poly(num,q),Poly(Epoly(b),q))
    assert rem.is_zero, b
    P=quo
    assert all(c.is_integer for c in P.all_coeffs())
    y0_5=int(P.eval(5))
    k0=((3-y0_5)*(-1)**b)%6
    cls=('b%6='+str(b%6)) if b%3==0 else ('b%12='+str(b%12))
    tab.setdefault(cls,set()).add(k0)
print("k0 by class:",tab)
# numeric: kappa = (y0 + k0 q^b)/q^b minimum over primes q=5 mod 6
mins={}
for qq in [p for p in primerange(5,2000) if p%6==5]:
    for b in [2,3,5,6,8,9,11,12,14,15,17,18,20,21,23,24]:
        Dq=qq*qq+qq+1; E=Ep(qq,b); qb=qq**b
        r=int(rpoly(b).subs(q,qq)) if not isinstance(rpoly(b),int) else rpoly(b)
        y0=(qb*r+2*Dq)//E
        assert (2*pow(c_pe(qq,b),-1,qb))%qb==y0
        k0=((3-y0)*(-1)**b)%6
        val=Fraction(y0+k0*qb,qb)
        cls=('b%6='+str(b%6)) if b%3==0 else ('b%12='+str(b%12))
        if cls not in mins or val<mins[cls][0]: mins[cls]=(val,qq,b,k0)
for c,v in mins.items(): print(c, float(v[0]), "at q,b,k0=",v[1:])
