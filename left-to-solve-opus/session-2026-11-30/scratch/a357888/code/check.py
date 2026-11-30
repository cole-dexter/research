import re, sys
from collections import defaultdict

def parse(path):
    res = defaultdict(list)
    for line in open(path):
        line=line.strip()
        if not line or line.startswith('#'): continue
        m = re.match(r'(\d+)\s+(\d+)\s+(.*)$', line)
        if not m: continue
        n=int(m.group(1)); a=int(m.group(2))
        pts=[tuple(map(int,t)) for t in re.findall(r'\((-?\d+),(-?\d+)\)', m.group(3))]
        res[n].append((a,pts))
    return res

def cross(u,v): return u[0]*v[1]-u[1]*v[0]
def sub(a,b): return (a[0]-b[0],a[1]-b[1])

def is_convex_gon(n,p):
    # exact Lean def, p periodic: p(k)=pts[k % n]
    if n<3 or len(p)!=n: return False
    P=lambda k: p[k%n]
    for i in range(n):
        for j in range(n):
            if j==i or j==(i+1)%n: continue
            if not cross(sub(P(i+1),P(i)), sub(P(j),P(i)))>0: return False
    return True

def area2(n,p):
    return sum(cross(p[i%n],p[(i+1)%n]) for i in range(n))

def edges(p):
    n=len(p); return [sub(p[(i+1)%n],p[i]) for i in range(n)]

def good(n,p,need2):
    E=set(edges(p))
    sym=[e for e in E if (-e[0],-e[1]) in E]
    for u in sym:
        for v in sym:
            if abs(cross(u,v))!=1: continue
            if not need2: return (u,v)
            w1=(u[0]+v[0],u[1]+v[1]); w2=(u[0]-v[0],u[1]-v[1])
            if all(x in E for x in [w1,w2,(-w1[0],-w1[1]),(-w2[0],-w2[1])]): return (u,v)
    return None

def sqlen(u): return u[0]**2+u[1]**2
def transform(p,u,v):
    # map u->(1,0), v->(0,1): M^{-1} with columns u,v ; inverse of [[u0,v0],[u1,v1]]
    d=u[0]*v[1]-u[1]*v[0]
    def f(x):
        a=( v[1]*x[0]-v[0]*x[1])*d   # since d=+-1, 1/d=d
        b=(-u[1]*x[0]+u[0]*x[1])*d
        return (a,b)
    q=[f(x) for x in p]
    if d<0: q=q[::-1]  # restore ccw
    return q

if __name__=='__main__':
    data=parse(sys.argv[1])
    lo=int(sys.argv[2]); hi=int(sys.argv[3])
    fails=[]
    for n in range(lo,hi+1):
        if n not in data: print('missing',n); continue
        oks=[]
        for a,p in data[n]:
            assert len(p)==n, (n,len(p))
            assert is_convex_gon(n,p), n
            assert area2(n,p)==a, (n,area2(n,p),a)
            r=good(n,p,n>=12)
            if r:
                q=transform(p,*r)
                assert is_convex_gon(n,q) and area2(n,q)==a
                E=edges(q)
                c1=sum(1 for e in E if sqlen(e)==1); c2=sum(1 for e in E if sqlen(e)==2)
                assert c1==4 and (n<12 or c2==4),(n,c1,c2)
            oks.append(r is not None)
        if not any(oks): fails.append(n)
        print(n, data[n][0][0], len(data[n]), oks)
    print('FAILS', fails)
