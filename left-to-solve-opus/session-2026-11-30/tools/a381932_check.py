# Exact check of NOELOO6's closed form: coefficient of r^(n-1) in the polynomial P_n(r) = [x^(n+1)] F^r(x)
# (F = exp(x)-1, F^r its r-fold iterate) equals -(n/(3*2^n))*(H_n - 1); plus the row 2 / row 20 numerators.
from fractions import Fraction as Q
from math import factorial
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 24
D=N+2  # keep coefficients x^0..x^(N+1)
def mul(a,b):
    c=[Q(0)]*D
    for i,ai in enumerate(a):
        if ai==0: continue
        for j in range(D-i):
            c[i+j]+=ai*b[j]
    return c
def expm1comp(g):  # exp(g)-1, g(0)=0
    res=[Q(0)]*D; p=[Q(1)]+[Q(0)]*(D-1)
    for k in range(1,D):
        p=mul(p,g)
        for i in range(D): res[i]+=p[i]/factorial(k)
    return res
iters=[[Q(0),Q(1)]+[Q(0)]*(D-2)]
for r in range(1,2*N+3):
    iters.append(expm1comp(iters[-1]))
def interp_coeffs(xs,ys):
    # Newton -> monomial coefficients, exact
    n=len(xs); coef=list(ys)
    for j in range(1,n):
        for i in range(n-1,j-1,-1):
            coef[i]=(coef[i]-coef[i-1])/(xs[i]-xs[i-j])
    poly=[Q(0)]*n
    for i in range(n-1,-1,-1):
        # poly = poly*(x - xs[i]) + coef[i]
        new=[Q(0)]*n
        for k in range(n-1):
            new[k+1]+=poly[k]
        for k in range(n):
            new[k]-=xs[i]*poly[k]
        new[0]+=coef[i]
        poly=new
    return poly
H=lambda n: sum(Q(1,i) for i in range(1,n+1))
bad=[]
for n in range(1,N+1):
    xs=[Q(r) for r in range(2*n+2)]
    ys=[iters[r][n+1] for r in range(2*n+2)]
    p=interp_coeffs(xs,ys)
    deg=max(k for k in range(len(p)) if p[k]!=0)
    # polynomial property: using more nodes must not change it (degree <= n expected)
    lhs=p[n-1] if n>=1 else None
    rhs=-(Q(n)/(3*2**n))*(H(n)-1)
    ok=(lhs==rhs)
    T2=abs(lhs.numerator)
    A=H(n).numerator-H(n).denominator
    if not ok: bad.append(n)
    print(n,'deg',deg,'closedform',ok,'|T(n,2)|',T2,'A064169(n)',A,'A064169(n-1)',(H(n-1).numerator-H(n-1).denominator) if n>1 else 0, 'match_n' if T2==A else 'MISMATCH_n')
print('closed form failures:',bad)
