import math
def lucas(n):
    a,b=2,1
    for _ in range(n): a,b=b,a+b
    return a
L=set()
for n in range(0,8):
    for k in (6*n+1,6*n+5):
        v=lucas(k); L.add(v); L.add(-v)
print(sorted(x for x in L if abs(x)<10**6))
# representation: 4x^2+3xy+9y^2 = m - z^3 - 3z = t >= 0.
# binary form Q(x,y) = 4x^2+3xy+9y^2, disc -135. Precompute represented values up to B.
B=2*10**6
rep=bytearray(B+1)
# 4x^2+3xy+9y^2 >= (135/16) y^2 ... bound |y| <= sqrt(16 B/135)*... ; x likewise sqrt(36B/135)
ymax=int(math.isqrt(16*B//135))+2
for y in range(-ymax,ymax+1):
    # solve for x range: 4x^2+3xy+9y^2<=B
    # x in [(-3y - sqrt(9y^2-16(9y^2-B)))/8, ...]
    disc=9*y*y-16*(9*y*y-B)
    if disc<0: continue
    s=math.isqrt(disc)
    lo=(-3*y-s)//8-1; hi=(-3*y+s)//8+1
    for x in range(lo,hi+1):
        v=4*x*x+3*x*y+9*y*y
        if 0<=v<=B: rep[v]=1
def represented(m):
    # z^3+3z <= m, and m - z^3-3z <= B
    out=[]
    for z in range(-200,201):
        t=m-z**3-3*z
        if 0<=t<=B and rep[t]: return z
    return None
for m in sorted(L):
    if abs(m)<10**5:
        print(m, represented(m))
# check non-Lucas small m
bad=[]
for m in range(-3000,3001):
    r=represented(m)
    if r is None and m not in L: bad.append(m)
print("nonrep nonLucas", bad[:50])
