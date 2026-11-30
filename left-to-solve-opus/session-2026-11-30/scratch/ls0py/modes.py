import math, sys
from fractions import Fraction
def check(p,q,K):
    # energy ~ q*i^2 + p*j^2 (a^2 : b^2 ratio), integer
    # enumerate Dirichlet energies up to bound large enough for K
    # area estimate: count of i,j>=1 with q i^2+p j^2<=T ~ pi T/(4 sqrt(pq))
    T=int(4*math.sqrt(p*q)*K/math.pi*1.5+ (q+p)*40*math.sqrt(K)+10*(p+q))
    Dl=[]
    i=1
    while q*i*i<=T:
        j=1
        while q*i*i+p*j*j<=T:
            Dl.append(q*i*i+p*j*j); j+=1
        i+=1
    Dl.sort()
    if len(Dl)<K: return None
    bad=[]
    for k in range(1,K+1):
        t=Dl[k-1]
        # Neumann count: i,j>=0 with q i^2 + p j^2 <= t
        Nc=0
        i=0
        while q*i*i<=t:
            Nc+= math.isqrt((t-q*i*i)//p)+1
            i+=1
        need=k+math.floor(4*math.sqrt(k/math.pi))+1
        if Nc<need: bad.append((k,Nc,need))
    return bad
K=int(sys.argv[1])
for (p,q) in [(1,1),(1,2),(1,3),(2,3),(1,4),(1,5),(3,5),(1,10),(7,10),(1,100),(13,17),(5,8),(8,13),(1,7),(4,9),(9,16),(16,25)]:
    b=check(p,q,K)
    print(p,q,"bad" if b else "ok", b[:5] if b else "")
