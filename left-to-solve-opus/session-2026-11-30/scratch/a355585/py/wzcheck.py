from math import comb, factorial
from fractions import Fraction as F
def a(m,k): return (-4)**k*comb(2*k,k)*comb(m+k,2*k) if 0<=k else 0
def G(m,k):
    if k<1 or k>m+2: return 0
    return F(-2*(2*m+3)*(-4)**k*factorial(m+k), factorial(k-1)**2*factorial(m+2-k))
ok=True
for m in range(0,25):
    for k in range(0,m+4):
        t=(m+2)*a(m+2,k)+7*(2*m+3)*a(m+1,k)+(m+1)*a(m,k)
        if t!=G(m,k+1)-G(m,k): ok=False; print("fail",m,k)
print("WZ certificate ok:",ok)
