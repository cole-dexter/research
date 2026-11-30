import itertools, sys
def groups():
    for n in range(2, 17): yield ("Z%d"%n, [n])
    for t in ([2,2],[2,2,2],[2,2,2,2],[3,3],[2,4],[2,6],[4,4],[2,2,4],[2,8],[3,6],[2,2,3]):
        yield ("x".join("Z%d"%i for i in t), t)
def check(mods):
    elems = list(itertools.product(*[range(m) for m in mods]))
    zero = tuple(0 for _ in mods)
    nz = [e for e in elems if e != zero]
    add = lambda a,b: tuple((x+y)%m for x,y,m in zip(a,b,mods))
    bad = []
    for mask in range(1, 1<<len(nz)):
        A = [nz[i] for i in range(len(nz)) if mask>>i & 1]
        L = len(A)
        found = [False]
        def dfs(s, used, seen, depth):
            if found[0]: return
            if depth == L: found[0] = True; return
            for i in range(L):
                if not used>>i & 1:
                    t = add(s, A[i])
                    if t in seen:
                        if not (depth == L-1 and t == zero): continue
                    seen.add(t); dfs(t, used | (1<<i), seen, depth+1)
                    if t != zero or depth != L-1: seen.discard(t)
                    elif t == zero: pass
                    if found[0]: return
        dfs(zero, 0, {zero}, 0)
        if not found[0]: bad.append(A); print("NOT sequenceable:", mods, A, flush=True); return bad
    return bad
for name, mods in groups():
    b = check(mods)
    print(name, "ok" if not b else "BAD", flush=True)
