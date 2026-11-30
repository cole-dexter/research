from fractions import Fraction as F
from sympy import Matrix, factorial, binomial, Rational
N = 26  # number of coefficients
def mul(a,b):
    c=[F(0)]*N
    for i,x in enumerate(a):
        if x==0: continue
        for j in range(N-i):
            c[i+j]+=x*b[j]
    return c
def inv(a):
    # a[0] != 0
    b=[F(0)]*N
    b[0]=1/a[0]
    for n in range(1,N):
        s=sum(a[k]*b[n-k] for k in range(1,n+1))
        b[n]=-s/a[0]
    return b
# solve f*(1+x+x^2 f)=1 iteratively
f=[F(0)]*N; f[0]=F(1)
for it in range(N+2):
    d=[F(0)]*N; d[0]=F(1); d[1]+=1
    for i in range(N-2): d[i+2]+=f[i]
    f=inv(d)
# check
d=[F(0)]*N; d[0]=F(1); d[1]+=1
for i in range(N-2): d[i+2]+=f[i]
chk=mul(f,d); assert chk[0]==1 and all(x==0 for x in chk[1:])
x2f=[F(0)]*N
for i in range(N-2): x2f[i+2]=f[i]
num=[F(0)]*N; num[0]=F(1)
for i in range(N): num[i]+=x2f[i]
num[2]-=1
den=[F(0)]*N; den[0]=F(1)
for i in range(N): den[i]+=x2f[i]
g=mul(num,inv(den))
print("f", [int(x) if x.denominator==1 else x for x in f[:12]])
print("g", [int(x) if x.denominator==1 else x for x in g[:12]])
def revert(n):
    p=[F(0)]*N; p[0]=F(1)
    for _ in range(n+1): p=mul(p,g)
    return p[n]/(n+1)
r=[revert(n) for n in range(N-1)]
print("revert", [int(x) if x.denominator==1 else x for x in r[:16]])
def robbins(n):
    p=Rational(1)
    for i in range(n): p*=factorial(3*i+1)/factorial(n+i)
    return p
for n in range(0,12):
    if 2*n >= N-1: break
    M=Matrix(n+1,n+1,lambda i,j: Rational(r[i+j].numerator, r[i+j].denominator))
    dt=M.det()
    print(n, dt, (-1)**(binomial(n+1,2))*robbins(n))
