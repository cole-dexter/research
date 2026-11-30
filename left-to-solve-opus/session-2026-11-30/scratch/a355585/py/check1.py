from fractions import Fraction as F
from math import comb
import mpmath as mp
mp.mp.dps = 40

def legendre7(m):
    return (-1)**m * sum((-4)**k * comb(2*k,k) * comb(m+k, m-k) for k in range(m+1))

# Legendre P_m(7) via recurrence
P=[1,7]
for n in range(1,40):
    P.append(((2*n+1)*7*P[n] - n*P[n-1])//(n+1))
assert all(legendre7(m)==P[m] for m in range(35)), "legendre mismatch"
print("legendre7 == P_m(7) for m<35")

# H(n) = 3F2(1/2,1-n,n+1;1,3/2;-3)
def H(n):
    s=F(0); k=0
    term=F(1)
    # sum_k (1/2)_k (1-n)_k (n+1)_k / ((1)_k (3/2)_k k!) (-3)^k
    tot=F(0)
    for k in range(0, n+1):
        t=F(1)
        for i in range(k):
            t *= F(1,2)+i
            t *= (1-n)+i
            t *= (n+1)+i
            t /= (1+i)*(F(3,2)+i)*(i+1)
        tot += t*(-3)**k
    return tot
for n in range(0,25):
    lhs = n*H(n)
    rhs = sum(P[k] for k in range(n))
    assert lhs==rhs, (n,lhs,rhs)
print("n*H(n) == sum_{k<n} P_k(7) for n<25")

# exact Lean integrand R(j,k)
def Rint(j,k):
    def f(y):
        c=mp.cos(y)
        x=mp.acosh(2/c-c)
        num=(1-mp.exp(-abs(j-k)*x)*mp.cos((j+k)*y)); den=mp.sinh(x)*c
        return num/den if den!=0 else mp.mpf(0)
    return mp.quad(f,[0,mp.pi/4,mp.pi/2])/mp.pi

# exact closed form: Delta_m = (2/pi) int_0^1 U_{2m}(u)/sqrt(4-u^2) du
# int_0^1 u^{2j}/sqrt(4-u^2) du = 4^j I_{2j}, I_k = int_0^{pi/6} sin^k ; represent as (a,b) meaning a*pi + b*sqrt3
def Iseq(K):
    I={0:(F(1,6),F(0))}
    for k in range(2,K+1,2):
        a,b=I[k-2]
        I[k]=(F(k-1,k)*a, F(k-1,k)*b - F(1,2)**(k-1)*F(1,2)/k)
    return I
import sympy as sp
u=sp.symbols('u')
N=40
I=Iseq(2*N+2)
def Delta(m):
    poly=sp.Poly(sp.chebyshevu(2*m,u),u)
    A=F(0);B=F(0)
    for (e,),co in poly.terms():
        co=F(int(co))
        a,b=I[e]
        A+=co*4**(e//2)*a; B+=co*4**(e//2)*b
    # (2/pi)(A pi + B sqrt3) = 2A + (2sqrt3/pi) B
    return 2*A, B
s=[F(0)];uu=[F(0)]
for m in range(N):
    r,i=Delta(m)
    s.append(s[-1]+r); uu.append(uu[-1]+i)
# check rational part conjecture
ok=all(s[n]==s[n-1]+F(P[n-1],3) for n in range(1,N+1))
print("rational part recursion holds for n<=%d:"%N, ok)
print([str(x) for x in s[:12]])
print([str(x) for x in uu[:12]])
# compare against Lean integrand numerically
mp.mp.dps=60
for n in [1,2,3,5,8,11,15,20,30]:
    val=Rint(n,0)
    cf=mp.mpf(s[n].numerator)/s[n].denominator + 2*mp.sqrt(3)/mp.pi*mp.mpf(uu[n].numerator)/uu[n].denominator
    val2=Rint(n,n)
    print(n, mp.nstr(val,25), mp.nstr(val-cf,5), mp.nstr(val2-cf,5))
