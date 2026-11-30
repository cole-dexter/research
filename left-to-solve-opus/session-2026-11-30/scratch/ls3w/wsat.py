import itertools, sys
# cube vertices 0..7 as 3-bit; edges differ in one bit
cube_edges = [(x, x ^ (1<<i)) for x in range(8) for i in range(3) if x < x ^ (1<<i)]
assert len(cube_edges) == 12
def all_copies(n):
    eidx = {}
    k = 0
    for a in range(n):
        for b in range(a+1, n):
            eidx[(a,b)] = k; k += 1
    copies = set()
    for verts in itertools.combinations(range(n), 8):
        for perm in itertools.permutations(verts):
            m = 0
            for (x,y) in cube_edges:
                a,b = perm[x], perm[y]
                if a > b: a,b = b,a
                m |= 1 << eidx[(a,b)]
            copies.add(m)
    return eidx, list(copies)
def closure(G, copies, full):
    changed = True
    while changed:
        changed = False
        for c in copies:
            miss = c & ~G
            if miss and (miss & (miss-1)) == 0:
                G |= miss; changed = True
    return G
if __name__ == "__main__":
    n = int(sys.argv[1])
    eidx, copies = all_copies(n)
    print("copies", len(copies))
    E = n*(n-1)//2
    full = (1<<E)-1
    # fix a copy on vertices 0..7 with identity labeling, missing edge cube_edges[0]
    base = 0
    for (x,y) in cube_edges: base |= 1 << eidx[(x,y)]
    e1 = 1 << eidx[cube_edges[0]]
    start = base & ~e1
    others = [i for i in range(E) if not (base >> i) & 1]
    print("others", len(others))
    for extra in range(0, 8):
        cnt = 0; ex = None
        for X in itertools.combinations(others, extra):
            G = start
            for i in X: G |= 1 << i
            if closure(G, copies, full) == full:
                cnt += 1
                if ex is None: ex = X
        print("edges", 11+extra, "saturating count", cnt, ex)
        sys.stdout.flush()
        if cnt: break
