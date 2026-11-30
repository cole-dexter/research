# Verification of all identities / bounds used in the omega(Q)=2, a>=3 proof.
import sympy as sp, random
from fractions import Fraction as Fr
exec(open('/tmp/claude-0/wf/scratch/r2pp/pat.py').read().split("if __name__")[0])
ok=True
# (1) e_b congruence: E_q*e_b == 2 D_q mod q^b, |e_b| <= 2q^{b-1}+2, e_b even
for b in range(2,25):
    if b%3==1: continue
    for qq in [5,11,17,23,29,41,101]:
        e=int(epoly(q,b).subs(q,qq)); E=int(Epoly(q,b).subs(q,qq)); D=qq*qq+qq+1
        ok&= (E*e-2*D)%qq**b==0 and abs(e)<=2*qq**(b-1)+2 and e%2==0
print('e_b congruence/bounds:',ok)
# (2) closed form D c = p^{e+2}+E
from base import cpe,Ep,Dp
ok2=all(Dp(x)*cpe(x,e)==x**(e+2)+Ep(x,e) for x in [5,11,17] for e in range(1,30))
print('closed form:',ok2)
# (3) G identity (generic integers)
ok3=True
for _ in range(500):
    x=random.choice([5,11,17,23]);y=random.choice([29,41,47]);a=random.choice([2,3,5,6,8]);b=random.choice([2,3,5,6])
    k=random.randrange(3,99,2);s=k-2
    P=x**a;R=y**b;cP=cpe(x,a);cR=cpe(y,b)
    F=k*cP*cR-s*P*R  # =2 at a solution
    G=s*Dp(x)*Dp(y)-k*x*x*y*y
    lhs=G*P*R; rhs=k*x*x*Ep(y,b)*P+k*y*y*Ep(x,a)*R+k*Ep(x,a)*Ep(y,b)-F*Dp(x)*Dp(y)
    ok3&=(lhs==rhs)
print('G identity (with F in place of 2):',ok3)
# (4) H=+-4C/delta, J, 2p-k identities (symbolic)
C33=p**5 - p**4 + p**3 - p**2*q - p*q**2 + p*q - p + q**5 - q**4 + q**3 - q + 1
C55=p**8 - p**7 - p**6 + p**5 + p**3*q**2 - 2*p**3 + p**2*q**3 - p**2*q**2 - p**2*q + p**2 - p*q**2 + 2*p + q**8 - q**7 - q**6 + q**5 - 2*q**3 + q**2 + 2*q - 1
C53=p**8 - p**7 - p**6 + p**5 - p**3*q - p**2*q**2 + p**2*q - p**2 + p*q - q**5 + q**4 - q**3 + 2*q**2 - q + 1
A33=p**3 + p**2*q - p**2 + p*q**2 - p*q + p + q**3 - q**2 + q
B33=p**5 - 2*p**4*q - p**4 - p**3*q**3 + 2*p**3*q**2 + 2*p**3*q - p**3 + 2*p**2*q**3 - 2*p**2*q**2 - p**2*q + 2*p**2 - 2*p*q**4 + 2*p*q**3 - p*q**2 - p*q + p + q**5 - q**4 - q**3 + 2*q**2 + q - 2
M53=p**6*q**2 - p**6 - p**5*q**2 + p**5 - p**3*q**3 + p**3*q**2 - p**3 + p**2*q**3 - p**2*q**2 + p**2 - p*q**3 + p*q**2 - p + 1
for (a,b),sign,C in [((3,3),4,C33),((5,5),-4,C55),((5,3),-4,C53)]:
    S=setup(a,b); d=S['d'];k=S['Nk']/d;v=S['Nv']/d;w=S['Nw']/d
    H=k*(k-2)-v*w
    print((a,b),'H == %d*C/delta:'%sign, sp.simplify(H-sign*C/d)==0)
    if (a,b)==(3,3):
        L=k*(p+q-1)-2*p*q
        print('   J == -4AB/delta^2:', sp.simplify(H-L**2-2*L+4+4*A33*B33/d**2)==0)
        print('   delta33 = p^3(q^2-1)+(q^3-q^2+1)(p^2-1):', sp.expand(d-(p**3*(q**2-1)+(q**3-q**2+1)*(p**2-1)))==0)
    if (a,b)==(5,3):
        print('   2p-k == 2*M53/delta:', sp.simplify(2*p-k-2*M53/d)==0)
        print('   delta53 = p^5(q^2-1)+(q^3-q^2+1)(p^4-p^2+p-1):', sp.expand(d-(p**5*(q**2-1)+(q**3-q**2+1)*(p**4-p**2+p-1)))==0)
    if (a,b)==(5,5):
        print('   delta55 = p^5(q^4-q^2+q-1)+(q^5-q^4+q^2-q+1)(p^4-p^2+p-1):', sp.expand(d-(p**5*(q**4-q**2+q-1)+(q**5-q**4+q**2-q+1)*(p**4-p**2+p-1)))==0)
    # v,w definitions
    print('   e_b(q)=',epoly(q,b),' e_a(p)=',epoly(p,a))
