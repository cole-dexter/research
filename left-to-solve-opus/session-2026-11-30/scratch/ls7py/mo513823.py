import itertools, sys
from collections import Counter
def check_claim(n, op):
    k = (n-1)//2
    if k == 0: return True
    for a in range(n):
        for b in range(n):
            if a==b: continue
            ca = Counter(op[a][x] for x in range(n) if x!=b)
            cb = Counter(op[b][y] for y in range(n) if y!=a)
            m = sum(min(ca[v], cb[v]) for v in ca)
            if m >= k: return True
    return False

def search(n):
    pairs = [(i,j) for i in range(n) for j in range(i,n)]
    op = [[None]*n for _ in range(n)]
    cnt = 0; bad = []
    def consistent():
        for a in range(n):
            for b in range(n):
                ab = op[a][b]
                if ab is None: continue
                for c in range(n):
                    l = op[ab][c]
                    ac = op[a][c]; bc = op[b][c]
                    if l is None or ac is None or bc is None: continue
                    r = op[ac][bc]
                    if r is None: continue
                    if l != r: return False
        return True
    def rec(idx):
        nonlocal cnt
        if idx == len(pairs):
            cnt += 1
            if not check_claim(n, op):
                bad.append([row[:] for row in op])
            return
        i,j = pairs[idx]
        for v in range(n):
            op[i][j] = v; op[j][i] = v
            if consistent():
                rec(idx+1)
            if len(bad) > 3: return
        op[i][j] = None; op[j][i] = None
    rec(0)
    return cnt, bad
for n in range(1, int(sys.argv[1])+1):
    cnt, bad = search(n)
    print(n, cnt, len(bad), bad[:2])
