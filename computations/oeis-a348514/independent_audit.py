import math,subprocess,random,re
from bisect import bisect_right

def sieve(n):
    s=bytearray([1])*(n+1);s[0]=s[1]=0
    for p in range(2,math.isqrt(n)+1):
        if s[p]:s[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p,v in enumerate(s) if v]

def check(N,G,lower):
    cap=2*N*G + G + 300
    primes=sieve(cap); ps=set(primes)
    def shift(n):
        x=n;y=1; factor=[]
        for i,p in enumerate(primes):
            if p*p>x:break
            while x%p==0:
                x//=p;y*=primes[i+1];factor.append(p)
        if x>1:
            y*=primes[bisect_right(primes,x)];factor.append(x)
        return y,len(set(factor))!=len(factor)
    cases=[];pairs=0
    for b in range(1,N+1):
        r,rep=shift(b)
        for j,p in enumerate(primes):
            if p==2 or p*b<=lower:continue
            k=p*b
            q,rem=divmod(2*k+1,r)
            if rem or q<=p or q-p>G or q not in ps:continue
            pairs+=1
            if primes[j+1]==q:
                sy,sqfree_fail=shift(k)
                assert sy==2*k+1 and sqfree_fail==(rep or b%p==0)
                cases.append((b,p,q-p))
    out=subprocess.check_output(['./small',str(N),str(G),str(lower)],text=True)
    recs=[tuple(map(int,v)) for v in re.findall(r'(?:squarefree|WITNESS) b=(\d+) p=(\d+) g=(\d+)',out)]
    assert sorted(recs)==sorted(cases)
    assert ('consecutive %s prime_pairs %s nonsquarefree 0'%(len(cases),pairs)) in out
    print(N,G,lower,len(cases),pairs)
for N,G,l in [(100,30,0),(1000,40,25),(500,60,1000),(1500,4,0)]:check(N,G,l)
rng=random.Random(348514)
v=[(a,m) for m in range(1,130) for a in range(1,140) if math.gcd(a,m)==1]
for _ in range(30000):
 a=rng.randrange(1,160000001);m=rng.randrange(1,160000001)
 if math.gcd(a,m)==1:v.append((a,m))
r=subprocess.run(['./invcheck'],input=''.join(f'{a} {m}\n' for a,m in v),capture_output=True,text=True,check=True)
assert list(map(int,r.stdout.split()))==[pow(a,-1,m) for a,m in v]
print('modular inverses matched',len(v),'Python arbitrary-precision results')
