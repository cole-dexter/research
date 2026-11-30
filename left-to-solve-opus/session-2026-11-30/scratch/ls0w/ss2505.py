import sys
def trim(a):
    while a and a[-1]==0: a.pop()
    return a
def padd(a,b,p):
    n=max(len(a),len(b)); r=[0]*n
    for i,x in enumerate(a): r[i]=x
    for i,x in enumerate(b): r[i]=(r[i]+x)%p
    return trim(r)
def pmul(a,b,p):
    if not a or not b: return []
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                r[i+j]=(r[i+j]+x*y)%p
    return trim(r)
def pdivmod(a,b,p):
    a=a[:]; q=[0]*max(1,len(a)-len(b)+1); inv=pow(b[-1],p-2,p)
    while len(a)>=len(b) and a:
        c=a[-1]*inv%p; d=len(a)-len(b); q[d]=c
        for i,y in enumerate(b): a[i+d]=(a[i+d]-c*y)%p
        trim(a)
    return trim(q),a
def pgcd(a,b,p):
    while b:
        _,r=pdivmod(a,b,p); a,b=b,r
    if a:
        inv=pow(a[-1],p-2,p); a=[x*inv%p for x in a]
    return a
def ppowmod(base,e,mod,p):
    r=[1]; b=pdivmod(base,mod,p)[1]
    while e:
        if e&1: r=pdivmod(pmul(r,b,p),mod,p)[1]
        b=pdivmod(pmul(b,b,p),mod,p)[1]; e>>=1
    return r
def run(p):
    m=(p-1)//2
    # f = x^9 + a x^7 - a x^3 - x ; represent as dict x-exp -> poly in a
    f={9:[1],7:[0,1],3:[0,p-1],1:[p-1]}
    F={0:[1]}
    for _ in range(m):
        G={}
        for e1,c1 in F.items():
            for e2,c2 in f.items():
                G[e1+e2]=padd(G.get(e1+e2,[]),pmul(c1,c2,p),p)
        F={e:c for e,c in G.items() if c}
    conds=[]
    for i in range(1,5):
        for j in range(1,5):
            conds.append(F.get(i*p-j,[]))
    g=[]
    for c in conds: g=pgcd(g,c,p) if g else (pgcd(c,c,p) if c else [])
    # remove (a^2-4) factors
    a24=[(p-4)%p,0,1]
    while g and len(g)>1:
        q,r=pdivmod(g,a24,p)
        if r: break
        g=q
    # also remove a-2 and a+2 individually
    for lin in ([p-2,1],[2,1]):
        while len(g)>1:
            q,r=pdivmod(g,lin,p)
            if r: break
            g=q
    if not g: return p,'all a (identically zero!)'
    deg=len(g)-1
    if deg==0: return p,'no solutions'
    # all roots in F_{p^2}?
    x=[0,1]
    xp2=ppowmod(x,p*p,g,p)
    h=padd(xp2,[0,p-1],p)  # x^{p^2}-x mod g
    g2=pgcd(g,h,p) if h else g
    rem=g[:]
    while True:
        d=pgcd(rem,g2,p)
        if len(d)<=1: break
        rem,_=pdivmod(rem,d,p)
    # count roots in F_p^2 vs outside
    return p,deg,len(rem)-1
for p in [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:
    print(run(p), flush=True)
