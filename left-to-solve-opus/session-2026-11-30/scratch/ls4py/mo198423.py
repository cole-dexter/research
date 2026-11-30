import itertools, sys
from fractions import Fraction
from math import comb

def matrices_with_margins(k, m, bound=None):
    # all k x k nonneg int matrices with row/col sums m, entries <= bound[i][j]
    res=[]
    def rec(i, colrem, rows):
        if i==k:
            if all(c==0 for c in colrem): res.append([r[:] for r in rows])
            return
        # choose row i
        def rowrec(j, rem, row):
            if j==k-1:
                v=rem
                if v<=colrem[j] and (bound is None or v<=bound[i][j]):
                    row.append(v)
                    newc=[colrem[t]-row[t] for t in range(k)]
                    rows.append(row[:]); rec(i+1,newc,rows); rows.pop()
                    row.pop()
                return
            hi=min(rem,colrem[j]) if bound is None else min(rem,colrem[j],bound[i][j])
            for v in range(hi+1):
                row.append(v); rowrec(j+1,rem-v,row); row.pop()
        rowrec(0,m,[])
    rec(0,[m]*k,[])
    return res

def C(n,r):
    if r<0 or r>n: return 0
    return comb(n,r)

def lhs_rhs(k,M,N,B):
    rhs=Fraction(comb(N,M))**(2*k-k*k)
    tot=Fraction(0)
    for A in matrices_with_margins(k,M,B):
        p=Fraction(1)
        for i in range(k):
            for j in range(k):
                num=C(B[i][j],A[i][j]); den=C(N-B[i][j],M-A[i][j])
                if den==0: p=Fraction(0); break
                p*=Fraction(num,den)
            if p==0: break
        tot+=p
    return tot,rhs

worst=None
for k in [2,3]:
    for N in range(2,8 if k==3 else 10):
        Bs=matrices_with_margins(k,N)
        for M in range(1,N):
            for B in Bs:
                l,r=lhs_rhs(k,M,N,B)
                ratio=l/r
                if worst is None or ratio<worst[0]:
                    worst=(ratio,k,M,N,B)
                if l<r:
                    print("COUNTER",k,M,N,B,float(l),float(r)); sys.stdout.flush()
    print("k",k,"worst so far",float(worst[0]),worst[1:])
