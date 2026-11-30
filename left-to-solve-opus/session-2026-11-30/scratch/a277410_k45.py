from fractions import Fraction as F
import sympy as sp
N=40
# bivariate polys as dict {(n,k):coef}, truncate x-degree <= N
def mul(a,b):
    c={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            if i+k<=N:
                c[(i+k,j+l)]=c.get((i+k,j+l),0)+u*v
    return c
def add(a,b):
    c=dict(a)
    for k,v in b.items(): c[k]=c.get(k,0)+v
    return {k:v for k,v in c.items() if v!=0}
def integ(p): return {(n+1,k):v/F(n+1) for (n,k),v in p.items() if n+1<=N}
def comp(p,q): # p(q(x,y),y) where q has no constant x-term
    res={}; powq={(0,0):F(1)}
    maxn=max(n for (n,k) in p) if p else 0
    for n in range(0,maxn+1):
        if n>0: powq=mul(powq,q)
        coeffs={(0,k):v for (m,k),v in p.items() if m==n}
        if coeffs: res=add(res,mul(coeffs,powq))
    return res
X={(1,0):F(1)}
A=dict(X)
for i in range(N):
    q=add(mul({(0,1):F(1)},A), mul({(0,0):F(1),(0,1):F(-1)},X))
    A=add(X, comp(integ(A),q))
T=lambda n,k: sp.factorial(n)*A.get((n,k),0)
x=sp.symbols('x')
for k in range(4,6):
    seq=[sp.Rational(T(n,k)) for n in range(0,N+1)]
    D=sp.prod([(1-(j+1)*x)**(2*(k-j)+1) for j in range(k+1)])
    ser=sum(seq[n]*x**n for n in range(N+1))
    num=sp.expand(sp.series(ser*D,x,0,N+1).removeO())
    # check numerator degree
    P=sp.Poly(num,x)
    print(k, 'seq', seq[:10], 'num deg', P.degree(), 'expected', k*(k+1)+k+1, 'lowest', min(m[0] for m in P.monoms()))
