import sys, ast, math, random, time
sys.path.insert(0,'.')
from ctiler3 import tileg
seeds=[]
for line in open(sys.argv[1]):
    if line.startswith("SEED"):
        txt=line[5:]; s=int(txt.split()[0]); rest=txt[txt.index("["):]
        S=ast.literal_eval(rest[:rest.index("]")+1]); seeds.append((frozenset(S),s))
area=lambda X: sum(k*(k+1) for k in X)
pairs=[(i,j) for i in range(len(seeds)) for j in range(i+1,len(seeds)) if not (seeds[i][0]&seeds[j][0])]
print("seeds",len(seeds),"disjoint pairs",len(pairs)); sys.stdout.flush()
rng=random.Random(int(sys.argv[5]))
LIM=float(sys.argv[4])
Nlo,Nhi=int(sys.argv[2]),int(sys.argv[3])
t0=time.time(); tries=0
cache={}
def tl(pieces,s):
    key=(tuple(sorted(str(p) for p in pieces)),s)
    if key in cache: return cache[key]
    r=tileg(pieces,s,LIM); cache[key]=r; return r
while time.time()-t0<float(sys.argv[6]):
    N=rng.randint(Nlo,Nhi)
    U=frozenset(range(1,N+1))
    i,j=rng.choice(pairs)
    a,ha=seeds[i]; b,hb=seeds[j]
    if not (a<=U and b<=U): continue
    R=sorted(U-a-b)
    if not R: continue
    # random split of R with square areas: try random assignment then fix via local moves
    TA=area(a); TB=area(b); TR=area(R)
    # choose sA s.t. sA^2 - TA in [0,TR] and sB^2 = TA+TB+TR - sA^2 square
    tot=TA+TB+TR
    opts=[]
    for sA in range(math.isqrt(TA)+1, math.isqrt(TA+TR)+1):
        rem=tot-sA*sA; sB=math.isqrt(rem)
        if sB*sB==rem and sB*sB>=TB: opts.append((sA,sB))
    if not opts: continue
    sA,sB=rng.choice(opts)
    need=sA*sA-TA
    # random subset of R with area need: randomized greedy + DP
    # DP over R for reachable sums with random order, then backtrack random
    order=R[:]; rng.shuffle(order)
    reach={0:None}
    for k in order:
        new={}
        for v in list(reach.keys()):
            w=v+k*(k+1)
            if w<=need and w not in reach and w not in new: new[w]=(v,k)
        reach.update(new)
    if need not in reach: continue
    RA=[]; v=need
    while v: pv,k=reach[v]; RA.append(k); v=pv
    RB=[k for k in R if k not in RA]
    # size sanity: largest piece fits
    if RA and max(RA)+2>sA and RA: continue
    if RB and max(RB)+2>sB: continue
    if ha>sA-2 and RA: continue
    if hb>sB-2 and RB: continue
    tries+=1
    pa=[(k,k,k+1) for k in RA]+[('A',ha,ha)]
    pb=[(k,k,k+1) for k in RB]+[('B',hb,hb)]
    rA=tl(pa,sA) if RA else {'A':(0,0,ha,ha)}
    if not rA: continue
    rB=tl(pb,sB) if RB else {'B':(0,0,hb,hb)}
    if rA and rB:
        print("FOUND N",N,"seedA",sorted(a),ha,"RA",sorted(RA),"sA",sA,rA,"seedB",sorted(b),hb,"RB",sorted(RB),"sB",sB,rB); sys.stdout.flush(); break
    if tries%200==0: print("tries",tries,"time %.0f"%(time.time()-t0)); sys.stdout.flush()
print("end tries",tries)
