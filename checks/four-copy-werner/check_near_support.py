"""Exact finite check for a rank-two matched parity block supported at distances 0 and 2."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

WORDS = [x for x in product(range(3), repeat=4) if sum(x) % 3 == 0]
DIST = [[sum(a != b for a, b in zip(x, y)) for y in WORDS] for x in WORDS]
ALL = frozenset(range(27))
NEAR = [frozenset(y for y in ALL if DIST[x][y] <= 2) for x in ALL]
PIVOT = tuple((WORDS.index(x), WORDS.index(y)) for x, y in [
    ((0, 0, 0, 0), (1, 2, 0, 0)), ((0, 0, 1, 2), (1, 2, 1, 2))])


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def maximal_rectangles():
    column_sets = {ALL}
    for neighbors in NEAR:
        column_sets.update([cols & neighbors for cols in column_sets])
    concepts = [(frozenset(x for x in ALL if cols <= NEAR[x]), cols)
                for cols in column_sets if cols]
    return [(rows, cols) for rows, cols in concepts if rows]


@lru_cache(None)
def balanced(s):
    return all((DIST[i][j] + DIST[j][k] + DIST[k][i]) % 2 == 0
               for i, j, k in combinations(s, 3))


@lru_cache(None)
def safe_one_side(s):
    if len(s) <= 4 or any(len({WORDS[x][j] for x in s}) <= 2 for j in range(4)):
        return True
    if balanced(s):
        return True
    return all(sorted([DIST[x][y], DIST[y][z], DIST[z][x]]) != [2, 2, 4]
               for x, y, z in combinations(s, 3))


@lru_cache(None)
def fibre_partners(x, y):
    equal = [i for i in range(4) if WORDS[x][i] == WORDS[y][i]]
    require(len(equal) == 2, "distance-two fibre required")
    def shift(a, t):
        word = list(WORDS[a])
        for j, s in zip(equal, (t, -t)):
            word[j] = (word[j] + s) % 3
        return WORDS.index(tuple(word))
    return [(shift(x, t), shift(y, t)) for t in (1, 2)]


def easy_central(rows, cols):
    diagonal = rows & cols
    if balanced(diagonal):
        return True
    return all(not any(u in rows and v in cols for u, v in fibre_partners(x, y))
               for x in diagonal for y in diagonal if DIST[x][y] == 2)


def component_labels(edges):
    rows = {x for x, _ in edges}
    cols = {y for _, y in edges}
    parent = list(range(54))
    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i
    for x in rows:
        for y in cols:
            if DIST[x][y] >= 3:
                parent[root(x)] = root(27 + y)
    return [root(i) for i in range(54)]


def pair_shape(rows, cols, diag):
    required = set(PIVOT) | {(x, x) for x in diag}
    labels = component_labels(required)
    def compatible(add):
        e = required | set(add)
        lab = component_labels(e)
        return all(lab[x] != lab[27+y] for x,y in e)
    if not compatible([]):
        return True, ()
    def unique(x, y):
        return not any(u in rows and v in cols and compatible([(x,y),(u,v)])
                       for u,v in fibre_partners(x,y))
    shape = []
    nuclear = True
    for x,y in combinations(diag, 2):
        xy, yx = compatible([(x,y)]), compatible([(y,x)])
        singleton = (not xy or unique(x,y)) and (not yx or unique(y,x))
        nuclear = nuclear and singleton
        if not xy and not yx:
            kind = 0
        elif not xy or not yx:
            kind = 1
        elif not singleton:
            kind = 2
        elif labels[x] == labels[y] or labels[27+x] == labels[27+y]:
            kind = 4
        else:
            kind = 3
        shape.append((DIST[x][y] % 2, kind))
    return nuclear, tuple(shape)


def signs(n):
    return [(1,*s) for s in product((1,-1), repeat=n-1)]


def flips(shape, n):
    edges = list(combinations(range(n), 2))
    return [tuple(k for k,((i,j),(par,_)) in enumerate(zip(edges,shape))
                  if s[i]*s[j] != (-1)**par) for s in signs(n)]


def relabel(shape, perm):
    d = dict(zip(combinations(range(len(perm)),2),shape))
    return tuple(d[tuple(sorted(pair))] for pair in combinations(perm,2))


def ordered_gap_coefficients(i, j, powers):
    return tuple(int(a<=i and b<=j) + int(a!=b and b<=i and a<=j) for a,b in powers)


def certify_order(shape, n):
    pairs = list(combinations(range(n),2))
    key = {p:k for k,p in enumerate(pairs)}
    powers = [(a,b) for a in range(n) for b in range(a,n)]
    atoms = set()
    for t, (_,kind) in enumerate(shape):
        i,j = pairs[t]
        if kind == 4:
            atoms.add(((i,j),(t,)))
        if kind != 0:
            continue
        for z in range(n):
            if z in (i,j):
                continue
            contributors = [(p,key[tuple(sorted((p,z)))]) for p in (i,j)]
            contributors = [(p,a) for p,a in contributors if shape[a][1]>=2]
            if contributors and all(shape[a][1]>=3 for _,a in contributors):
                smallest = min(p for p,_ in contributors)
                atoms.add((tuple(sorted((smallest,z))),tuple(sorted(a for _,a in contributors))))
    atoms = sorted(atoms)
    demands = []
    for wrong in set(flips(shape,n)):
        monomials = [ordered_gap_coefficients(*pairs[k],powers) for k in wrong]
        demands.append(tuple(4*sum(m[j] for m in monomials) for j in range(len(powers))))
    costs = [a for _,a in atoms]
    values = [ordered_gap_coefficients(*p,powers) for p,_ in atoms]
    # Each atomic contribution pays 8*a_i*a_j, each sign flip costs 4*a_i*a_j.
    # Enumerate certificates with nonnegative quarter weights and arc capacity one.
    def search(t, cap, have):
        if any(all(h>=v for h,v in zip(have,d)) for d in demands):
            return True
        if t==len(atoms):
            return False
        allowed = min(cap[k] for k in costs[t])
        for w in range(allowed,-1,-1):
            newcap = cap[:]
            for k in costs[t]:
                newcap[k]-=w
            if search(t+1,newcap,[h+2*w*v for h,v in zip(have,values[t])]):
                return True
        return False
    return search(0,[4]*len(shape),[0]*len(powers))


def main():
    rects = maximal_rectangles()
    containing = [[(r,c) for r,c in rects if x in r and y in c] for x,y in PIVOT]
    counts=Counter()
    types=set()
    for u,v in containing[0]:
        for s,t in containing[1]:
            rows,cols=u|s,v|t
            counts["pairs"]+=1
            if safe_one_side(rows) or safe_one_side(cols):
                counts["one-side"]+=1
                continue
            if easy_central(rows,cols):
                counts["central"]+=1
                continue
            counts["support masks requiring diagonal subsets"]+=1
            base=sorted(rows&cols)
            for size in range(3,len(base)+1):
                for diag in combinations(base,size):
                    if balanced(diag):
                        continue
                    easy,shape=pair_shape(rows,cols,diag)
                    if easy:
                        continue
                    if any(all(shape[k][1]==4 for k in wr) for wr in flips(shape,size)):
                        continue
                    types.add((size,min(relabel(shape,p) for p in permutations(range(size)))))
    orders=0
    for n,shape in sorted(types):
        for ordered in {relabel(shape,p) for p in permutations(range(n))}:
            require(certify_order(ordered,n), ("unproved ordered template",n,ordered))
            orders+=1
    print("Maximal near rectangles:",len(rects))
    print("Rectangle pairs:", counts["pairs"], "one-side:", counts["one-side"],
          "central:", counts["central"], "diagonal subsets:",counts["support masks requiring diagonal subsets"])
    print("Remaining abstract shapes:",len(types),"ordered certificates:",orders)
    require((len(rects),counts["pairs"],counts["one-side"],counts["central"],
             counts["support masks requiring diagonal subsets"],len(types),orders)
            ==(1260,1849,1401,384,64,9,660),"coverage totals")

if __name__ == "__main__":
    main()
