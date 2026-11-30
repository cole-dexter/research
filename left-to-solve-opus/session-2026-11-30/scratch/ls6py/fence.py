import itertools
def ideals(alpha):
    N=sum(alpha)+1
    # relations: list of (smaller, larger)
    rel=[]
    start=0
    for j,a in enumerate(alpha):
        for x in range(start,start+a):
            y=x+1
            if j%2==0: rel.append((x,y))  # y in A -> x in A : x<y
            else: rel.append((y,x))
        start+=a
    res=[]
    for mask in range(1<<N):
        ok=all(not((mask>>big)&1) or ((mask>>small)&1) for small,big in rel)
        if ok: res.append(mask)
    return N,res
def ranks(alpha):
    N,I=ideals(alpha)
    r=[0]*(N+1)
    for m in I: r[bin(m).count('1')]+=1
    return r
def symmetric(r):
    n=len(r)-1
    return all(r[k]==r[n-k] for k in range(n+1))
def interl(r,rev):
    n=len(r)-1
    def rk(i):
        k = i//2 if i%2==0 else n - i//2
        return n-k if rev else k
    return all(r[rk(i)]<=r[rk(i+1)] for i in range(n))
def shifts(alpha):
    if len(alpha)==1: return [0]
    if len(alpha)%2==0: return [-1]
    if alpha[0]>alpha[-1]: return [-1]
    if alpha[0]<alpha[-1]: return [1]
    inner=alpha[1:-1]
    if inner==[]: 
        # inner empty: sum 0, vertices 1, ranks [1,1] symmetric
        r=[1,1]
    else: r=ranks(inner)
    if symmetric(r): return [0]
    out=[]
    if interl(r,False): out.append(-1)
    if interl(r,True): out.append(1)
    return out
def compatible(r,shift):
    # necessary: decomposition into intervals with lo+hi in {n, n+shift}; check via greedy: count
    n=len(r)-1
    # r as multiset of intervals: intervals nested around centers; compute via LP small: brute force recursion
    from functools import lru_cache
    # intervals [lo,hi] with hi = n-lo or n+shift-lo; each covers ranks lo..hi; need exact r
    ivs=[]
    for lo in range(n+1):
        for s in set([0,shift]):
            hi=n+s-lo
            if lo<=hi<=n: ivs.append((lo,hi))
    # solve r = sum c_iv * indicator ; integer nonneg; small: DFS over ranks from 0 upward
    import itertools
    best=[False]
    def dfs(k,cur,idx_used):
        pass
    # simple: use scipy milp
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    A=np.array([[1 if lo<=k<=hi else 0 for (lo,hi) in ivs] for k in range(n+1)])
    res=milp(c=np.zeros(len(ivs)),constraints=LinearConstraint(A,r,r),integrality=np.ones(len(ivs)),bounds=Bounds(0,np.inf))
    return res.status==0
def comps(total,maxlen=7):
    if total==0: yield []; return
    for a in range(1,total+1):
        for rest in comps(total-a):
            yield [a]+rest
bad=[]
for tot in range(1,10):
    for alpha in comps(tot):
        r=ranks(alpha)
        sh=shifts(alpha)
        if not sh or not any(compatible(r,s) for s in sh):
            bad.append((alpha,r,sh))
print(len(bad)); 
for b in bad[:30]: print(b)
