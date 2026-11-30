import sys, math, time
sys.path.insert(0,'.')
from ctiler3 import tileg
M=int(sys.argv[1]); LIM=float(sys.argv[2])
# subsets J of {2..M} with no two consecutive, area sum 2 j^2 square
found=[]; cnt=0; unk=0
t0=time.time()
def rec(j,J,A):
    global cnt,unk
    if j>M:
        if len(J)>=2:
            s=math.isqrt(A)
            if s*s==A and s>=2*max(J):
                cnt+=1
                pieces=[(('D',x),x,2*x) for x in J]
                r=tileg(pieces,s,LIM)
                if r: found.append((list(J),s,r)); print("DOMSEED",s,J,r); sys.stdout.flush()
                elif r is None: unk+=1
        return
    rec(j+1,J,A)
    J.append(j); rec(j+2,J,A+2*j*j); J.pop()
rec(2,[],0)
print("cands",cnt,"found",len(found),"unk",unk,"%.0fs"%(time.time()-t0))
