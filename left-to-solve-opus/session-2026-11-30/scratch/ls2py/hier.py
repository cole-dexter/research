import sys, ast, math, random, time
sys.path.insert(0,'.')
from ctiler3 import tileg
seeds=[]
for line in open(sys.argv[1]):
    if line.startswith("SEED"):
        txt=line[5:]; s=int(txt.split()[0]); rest=txt[txt.index("["):]
        S=ast.literal_eval(rest[:rest.index("]")+1]); seeds.append((frozenset(S),s))
print("seeds",len(seeds)); sys.stdout.flush()
area=lambda X: sum(k*(k+1) for k in X)
LIM=float(sys.argv[4])
for N in range(int(sys.argv[2]),int(sys.argv[3])+1):
    U=frozenset(range(1,N+1)); T=area(U)
    t0=time.time(); tries=0; found=None
    cands=[]
    for b,hb in seeds:
        if not b<=U: continue
        A=T-area(b); s=math.isqrt(A)
        if s*s!=A: continue
        rest=U-b
        if s< max(rest)+2: continue
        for a,ha in seeds:
            if a<=rest and ha<=s-2:
                cands.append((b,hb,a,ha,s))
    random.shuffle(cands)
    print("N",N,"cands",len(cands)); sys.stdout.flush()
    for b,hb,a,ha,s in cands:
        rest=U-b
        L=sorted(rest-a)
        pieces=[(k,k,k+1) for k in L]+[('blk',ha,ha)]
        tries+=1
        r=tileg(pieces,s,LIM)
        if r:
            found=(b,hb,a,ha,s,r); break
    print("N",N,"tries",tries,"time %.0f"%(time.time()-t0), "FOUND" if found else "none"); sys.stdout.flush()
    if found:
        b,hb,a,ha,s,r=found
        print("PART1 seed",sorted(b),hb); print("PART2 side",s,"block seed",sorted(a),ha,"tiling",r); sys.stdout.flush()
        break
