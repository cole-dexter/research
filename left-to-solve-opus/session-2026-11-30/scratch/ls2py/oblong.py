import sys, math, itertools, time
sys.setrecursionlimit(100000)
def tile(S, s, limit=2e6):
    # S list of k; pieces k x (k+1). Fill grid of s x s; heights skyline approach using grid occupancy
    pieces=sorted(S, reverse=True)
    grid=[0]*s  # bitmask per row (row index y), bit x
    full=(1<<s)-1
    used=[False]*len(pieces)
    place=[None]*len(pieces)
    nodes=[0]
    def first_empty():
        for y in range(s):
            if grid[y]!=full:
                row=grid[y]
                x=( ~row & (row+1)).bit_length()-1
                return x,y
        return None
    def rec():
        nodes[0]+=1
        if nodes[0]>limit: raise TimeoutError
        fe=first_empty()
        if fe is None: return True
        x,y=fe
        # width of free run at row y starting at x
        row=grid[y]; run=0
        while x+run<s and not (row>>(x+run))&1: run+=1
        tried=set()
        for i,k in enumerate(pieces):
            if used[i]: continue
            for (w,h) in ((k,k+1),(k+1,k)):
                if w>run or y+h>s: continue
                if (k,w) in tried: continue
                tried.add((k,w))
                mask=((1<<w)-1)<<x
                ok=all(not(grid[y+j]&mask) for j in range(h))
                if not ok: continue
                for j in range(h): grid[y+j]|=mask
                used[i]=True; place[i]=(x,y,w,h)
                if rec(): return True
                used[i]=False
                for j in range(h): grid[y+j]&=~mask
        return False
    try:
        r=rec()
    except TimeoutError:
        return None
    return dict(zip(pieces,place)) if r else False
if __name__=="__main__":
    for N in range(2,13):
        cnt=0
        for r in range(2,N+1):
            for S in itertools.combinations(range(1,N+1),r):
                if N not in S: continue
                A=sum(k*(k+1) for k in S); s=math.isqrt(A)
                if s*s!=A: continue
                if s< max(S)+2: continue
                res=tile(list(S),s,limit=3e5)
                if res: print("TILE",N,S,s,res); cnt+=1
                elif res is None: print("TIMEOUT",S,s)
        print("N",N,"tileable sets with max N:",cnt); sys.stdout.flush()
