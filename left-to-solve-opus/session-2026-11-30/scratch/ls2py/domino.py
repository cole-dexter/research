import sys, math, random, time
sys.path.insert(0,'.')
from ctiler3 import tileg
rng=random.Random(int(sys.argv[1])); TMAX=float(sys.argv[2]); LIM=float(sys.argv[3])
Nlo,Nhi=int(sys.argv[4]),int(sys.argv[5])
t0=time.time(); tries=0; tiled_parts=0
def area_p(p): return p[1]*p[2]
while time.time()-t0<TMAX:
    N=rng.randint(Nlo,Nhi)
    # choose pairing: random set of disjoint consecutive pairs among [a..N]
    a=rng.randint(6,12)
    pieces=[]
    k=N
    while k>=a:
        if k-1>=a and rng.random()<0.85:
            pieces.append((('D',k-1,k),k,2*k)); k-=2
        else:
            pieces.append((('O',k),k,k+1)); k-=1
    for j in range(1,a): pieces.append((('O',j),j,j+1))
    T=sum(area_p(p) for p in pieces)
    # choose number of parts 2 or 3 with even sides: random split of pieces by greedy + DP to hit square areas
    nparts=rng.choice([2,2,3])
    # random target sides
    # assign largest pieces round-robin randomly then adjust small pieces via subset-sum DP for area
    order=sorted(pieces,key=lambda p:-area_p(p))
    parts=[[] for _ in range(nparts)]
    big=[p for p in order if max(p[1],p[2])>=14]; small=[p for p in order if max(p[1],p[2])<14]
    for p in big: parts[rng.randrange(nparts)].append(p)
    # sides: need each part area + some small = square; choose side s_i >= sqrt(area_i)
    # distribute small pieces: try random assignment many times
    ok=False
    for _ in range(300):
        assign=[rng.randrange(nparts) for _ in small]
        areas=[sum(area_p(p) for p in parts[i])+sum(area_p(small[j]) for j in range(len(small)) if assign[j]==i) for i in range(nparts)]
        if all(math.isqrt(A)**2==A for A in areas):
            ok=True; break
    if not ok: continue
    full=[parts[i]+[small[j] for j in range(len(small)) if assign[j]==i] for i in range(nparts)]
    sides=[math.isqrt(sum(area_p(p) for p in P)) for P in full]
    if any(len(P)<2 for P in full): continue
    if any(max(max(p[1],p[2]) for p in P)>s for P,s in zip(full,sides)): continue
    tries+=1
    res=[]
    good=True
    for P,s in zip(full,sides):
        r=tileg(P,s,LIM)
        if not r: good=False; break
        res.append((s,r)); tiled_parts+=1
    if good:
        print("FOUND N",N); 
        for (s,r),P in zip(res,full): print(" side",s,"pieces",[p[0] for p in P],"tiling",r)
        sys.stdout.flush(); break
print("tries",tries,"tiled parts",tiled_parts,"time %.0f"%(time.time()-t0))
