import itertools, random, sys
from fractions import Fraction
def perms_cycles(n):
    res = []
    for p in itertools.permutations(range(n)):
        seen = [False]*n; cyc = []
        for i in range(n):
            if not seen[i]:
                c = []; j = i
                while not seen[j]:
                    seen[j] = True; c.append(j); j = p[j]
                cyc.append(c)
        res.append(cyc)
    return res
def downsets(shape):
    pts = list(itertools.product(*[range(s) for s in shape]))
    # enumerate down-sets by antichain recursion: simple brute force over subsets if small
    N = len(pts)
    idx = {p:i for i,p in enumerate(pts)}
    below = []
    for p in pts:
        m = 0
        for q in pts:
            if all(a<=b for a,b in zip(q,p)): m |= 1<<idx[q]
        below.append(m)
    res = set()
    def rec(i, cur):
        if i == N: res.add(cur); return
        # decide include pts[i] (in order such that predecessors come first lexicographically)
        rec(i+1, cur)
        if (below[i] & ~(1<<i)) & ~cur == 0:
            rec(i+1, cur | (1<<i))
    rec(0, 0)
    return sorted(res), N
def En(sets, N, cyc_list):
    n = len(sets)
    tot = 0
    for cyc in cyc_list:
        prod = 1
        for c in cyc:
            m = (1<<N)-1
            for i in c: m &= sets[i]
            prod *= bin(m).count('1')
        # weight: E = count/N per cycle
        tot += (-1)**(len(cyc)-1) * Fraction(prod, N**len(cyc))
    return tot
shape = tuple(int(x) for x in sys.argv[1].split(','))
n = int(sys.argv[2]); mode = sys.argv[3]
D, N = downsets(shape)
print("downsets", len(D), "points", N, flush=True)
cl = perms_cycles(n)
mn = None
if mode == 'all':
    for combo in itertools.combinations_with_replacement(range(len(D)), n):
        v = En([D[i] for i in combo], N, cl)
        if mn is None or v < mn: mn = v; arg = combo
        if v < 0: print("NEGATIVE", v, [bin(D[i]) for i in combo]); break
else:
    random.seed(1)
    for t in range(int(mode)):
        combo = [random.randrange(len(D)) for _ in range(n)]
        v = En([D[i] for i in combo], N, cl)
        if mn is None or v < mn: mn = v; arg = combo
        if v < 0: print("NEGATIVE", v, [bin(D[i]) for i in combo]); break
print("min", mn)
