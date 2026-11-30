import sys, ast
seeds=[]; unks=[]
for line in open(sys.argv[1]):
    if line.startswith("SEED"):
        parts=line.split(" ",3)
        s=int(parts[1]); rest=parts[2:]
        # parse list
        txt=line[len("SEED ")+len(parts[1])+1:]
        lst_end=txt.index("]")+1
        S=ast.literal_eval(txt[:lst_end])
        seeds.append((frozenset(S),s))
    elif line.startswith("UNK"):
        txt=line[4:]; s=int(txt.split()[0]); S=ast.literal_eval(txt[txt.index("["):])
        unks.append((frozenset(S),s))
print("seeds",len(seeds),"unk",len(unks))
use_unk = len(sys.argv)>2
pool=seeds+(unks if use_unk else [])
bymax={}
for S,s in pool: bymax.setdefault(max(S),[]).append((S,s))
def solve(R,parts,N):
    if not R: return list(parts) if len(parts)>=2 else None
    m=max(R)
    for S,s in bymax.get(m,[]):
        if S<=R:
            if not parts and S==R: continue
            parts.append((sorted(S),s))
            r=solve(R-S,parts,N)
            if r: return r
            parts.pop()
    return None
Mx=max(max(S) for S,s in pool)
for N in range(2,Mx+1):
    r=solve(frozenset(range(1,N+1)),[],N)
    print(N, r)
# disjoint pairs stats
