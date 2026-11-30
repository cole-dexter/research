import sys, ast
seeds=[]; unks=[]
for line in open(sys.argv[1]):
    if line.startswith("SEED") or line.startswith("UNK"):
        tag,rest=line.split(" ",1)
        s=int(rest.split()[0]); txt=rest[rest.index("["):]; S=ast.literal_eval(txt[:txt.index("]")+1])
        (seeds if tag=="SEED" else unks).append((frozenset(S),s,tag))
pool=seeds+unks
bymax={}
for S,s,tag in pool: bymax.setdefault(max(S),[]).append((S,s,tag))
sols=[]
def solve(R,parts,N,limit):
    if len(sols)>=limit: return
    if not R:
        if len(parts)>=2: sols.append(list(parts))
        return
    m=max(R)
    for S,s,tag in bymax.get(m,[]):
        if S<=R:
            if not parts and S==R: continue
            parts.append((sorted(S),s,tag)); solve(R-S,parts,N,limit); parts.pop()
for N in range(2,22):
    sols.clear(); solve(frozenset(range(1,N+1)),[],N,200)
    nk=[s for s in sols if all(p[2]=="SEED" for p in s)]
    print(N,"covers",len(sols),"all-known",len(nk))
    for s in sols[:5]: print("   ",[(p[1],p[2],p[0]) for p in s])
