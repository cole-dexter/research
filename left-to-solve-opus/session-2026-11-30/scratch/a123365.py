import sys
N=int(sys.argv[1])
# smallest prime factor sieve
spf=list(range(N+1))
i=2
while i*i<=N:
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
    i+=1
def phi_pp(p,m): return p**m-p**(m-1) if m>=1 else 1
def c_pp(p,e):
    if p==3:
        # brute force small
        q=3**e; return len({pow(x,3,q) for x in range(q)})
    s=0; i=0
    while 3*i<e:
        s+=phi_pp(p,e-3*i); i+=1
    return 1+(s//3 if p%3==1 else s)
# verify formula vs brute force for small prime powers
for p in (2,5,7,11,13):
    for e in range(1,5):
        q=p**e
        if q<20000: assert c_pp(p,e)==len({pow(x,3,q) for x in range(q)}),(p,e)
bad=[]; near=[]
for k in range(1,N+1):
    n=k; c=1
    while n>1:
        p=spf[n]; e=0
        while n%p==0: n//=p; e+=1
        c*=c_pp(p,e)
    lhs=3*c; rhs=k+2
    is_term=(k==1) or (spf[k]==k and k%6==1)
    if (lhs==rhs)!=is_term: bad.append(k)
print('N',N,'mismatches',bad[:20])
