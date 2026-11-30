# power series check up to degree D
D=400
def mul(a,b):
    c=[0]*(D+1)
    for i,x in enumerate(a):
        if x==0: continue
        for j in range(D+1-i):
            if b[j]: c[i+j]+=x*b[j]
    return c
def inv_poch(step,n):
    # 1/prod_{j<n}(1-q^{step(j+1)}) as series
    s=[0]*(D+1); s[0]=1
    for j in range(n):
        e=step*(j+1)
        if e>D: break
        for t in range(e,D+1):
            s[t]+=s[t-e]
    return s
def shift(a,e):
    c=[0]*(D+1)
    for i in range(D+1-e): c[i+e]=a[i]
    return c
def nahm(a,b):
    tot=[0]*(D+1)
    r=0
    while 3*r*r+a*r<=D:
        s=0
        while 3*r*r+31*r*s+93*s*s+a*r+b*s<=D:
            e=3*r*r+31*r*s+93*s*s+a*r+b*s
            term=shift(mul(inv_poch(1,r),inv_poch(31,s)),e)
            tot=[x+y for x,y in zip(tot,term)]
            s+=1
        r+=1
    return tot
def rr(shiftv, sub):
    tot=[0]*(D+1)
    n=0
    while sub*(n*n+shiftv*n)<=D:
        e=sub*(n*n+shiftv*n)
        term=shift(inv_poch(sub,n),e)
        tot=[x+y for x,y in zip(tot,term)]
        n+=1
    return tot
L=nahm(0,0)
for (c,a,b) in [(2,5,31),(8,9,62),(9,11,62)]:
    L=[x+y for x,y in zip(L,shift(nahm(a,b),c))]
R1=mul(rr(1,1),rr(0,31)); R2=shift(mul(rr(0,1),rr(1,31)),6)
R=[x-y for x,y in zip(R1,R2)]
diff=[i for i in range(D+1) if L[i]!=R[i]]
print("first diffs",diff[:10])
print(L[:20]); print(R[:20])
