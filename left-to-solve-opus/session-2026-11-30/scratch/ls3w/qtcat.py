import itertools, sys
from math import gcd
from collections import Counter
def compositions(total, parts):
    if parts == 0:
        if total == 0: yield ()
        return
    for a in range(total+1):
        for rest in compositions(total-a, parts-1):
            yield (a,)+rest
def check(r, s):
    T = sum(r*(i+1)//s for i in range(s) if i+1 < s)
    lhs = Counter(); rhs = Counter()
    npaths = 0; nmax = 0
    for x in compositions(r, s):
        h = 0; ok = True; maximal = False
        for i in range(s):
            h += x[i]
            if i+1 < s:
                if not (s*h < r*(i+1)): ok = False; break
                if s*h + 1 == r*(i+1): maximal = True
        if not ok: continue
        npaths += 1
        sub = sum(x[i]*(s-1-i) for i in range(s))
        area = max(T - sub, 0)
        deg = 0
        for i in range(1, s):
            for j in range(i, s):
                if j+1 < s:
                    z = s*sum(x[i:j+1]) - r*(j-i+1)
                    a = x[i-1] if z < 0 else x[i]
                    deg += min(a, abs(z)//s)
        dinv = max(T - deg - area, 0)
        lhs[(area, dinv)] += 1
        if maximal:
            nmax += 1
            a, b = area, dinv
            if a <= b:
                for k in range(a, b+1): rhs[(k, a+b-k)] += 1
            else:
                for k in range(b+1, a): rhs[(k, a+b-k)] -= 1
    diff = Counter(lhs); diff.subtract(rhs)
    diff = {k:v for k,v in diff.items() if v != 0}
    return npaths, nmax, diff, lhs
for r in range(1, int(sys.argv[1])+1):
    for s in range(2, int(sys.argv[2])+1):
        if gcd(r, s) != 1: continue
        npaths, nmax, diff, lhs = check(r, s)
        # catalan number check
        from math import comb
        cat = comb(r+s, r)//(r+s)
        sym = all(lhs[(a,b)] == lhs[(b,a)] for (a,b) in lhs)
        print(r, s, "paths", npaths, "cat", cat, "max", nmax, "qt-sym", sym, "OK" if not diff else ("DIFF %s" % (sorted(diff.items())[:6])))
        sys.stdout.flush()
