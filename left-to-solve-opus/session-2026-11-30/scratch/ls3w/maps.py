import sys, itertools
from collections import defaultdict
def fpf_involutions(elems):
    if not elems:
        yield {}
        return
    a = elems[0]
    for i in range(1, len(elems)):
        b = elems[i]
        rest = elems[1:i] + elems[i+1:]
        for inv in fpf_involutions(rest):
            d = dict(inv); d[a] = b; d[b] = a
            yield d
def orbits(F, gens):
    seen = [-1]*F; comps = []
    for s in range(F):
        if seen[s] >= 0: continue
        stack = [s]; seen[s] = len(comps); comp = [s]
        while stack:
            x = stack.pop()
            for g in gens:
                y = g[x]
                if seen[y] < 0:
                    seen[y] = len(comps); comp.append(y); stack.append(y)
        comps.append(comp)
    return comps
def run(e):
    F = 4*e
    # flags: edge k, local index 0..3; tau0: 0<->1, 2<->3 ; tau2: 0<->2, 1<->3
    t0 = [0]*F; t2 = [0]*F
    for k in range(e):
        b = 4*k
        t0[b]=b+1; t0[b+1]=b; t0[b+2]=b+3; t0[b+3]=b+2
        t2[b]=b+2; t2[b+2]=b; t2[b+1]=b+3; t2[b+3]=b+1
    realized_nonor = set(); realized_or = set()
    cnt = 0
    for inv in fpf_involutions(list(range(F))):
        t1 = [inv[x] for x in range(F)]
        cnt += 1
        if len(orbits(F, [t0,t1,t2])) != 1: continue
        V = orbits(F, [t1,t2]); Fa = orbits(F, [t0,t1])
        d = tuple(sorted(len(c)//2 for c in V)); t = tuple(sorted(len(c)//2 for c in Fa))
        # orientable iff bipartite flag graph
        side = [-1]*F; side[0]=0; stack=[0]; bip=True
        while stack and bip:
            x = stack.pop()
            for g in (t0,t1,t2):
                y=g[x]
                if side[y]<0: side[y]=1-side[x]; stack.append(y)
                elif side[y]==side[x]: bip=False; break
        if bip: realized_or.add((d,t))
        else: realized_nonor.add((d,t))
    print("e",e,"involutions",cnt)
    def parts(total, k, mx=None):
        if mx is None: mx = total
        if k == 0:
            if total == 0: yield ()
            return
        for a in range(min(total, mx), 0, -1):
            for rest in parts(total-a, k-1, a):
                yield (a,)+rest
    missing = []
    for n in range(1, e+1):
        for m in range(1, e+1-n):
            if n + m > e: continue
            for d in parts(2*e, n):
                for t in parts(2*e, m):
                    key = (tuple(sorted(d)), tuple(sorted(t)))
                    if key not in realized_nonor:
                        missing.append((key, key in realized_or))
    print("missing nonorientable:", missing)
for e in range(2, int(sys.argv[1])+1):
    run(e)
