import sys
sys.setrecursionlimit(10000)
def count(n):
    # DFS over ascent sequences avoiding 201 (positions i<j<k with w_j < w_k < w_i)
    if n==0: return 1
    cnt=0
    seq=[0]
    def ok_add(seq,v):
        # new element as k: exists i<j<len with w_j < v < w_i
        # maintain: for each prefix, check pairs; O(len^2) fine for small n
        m=len(seq)
        maxsofar=-1
        # need i<j: w_i > v and w_j < v with i<j
        seen_big=False
        for x in seq:
            if seen_big and x< v: return False
            if x> v: seen_big=True
        return True
    def rec(seq,asc):
        nonlocal cnt
        if len(seq)==n: cnt+=1; return
        for v in range(0,asc+2):
            if ok_add(seq,v):
                seq.append(v)
                rec(seq, asc+(1 if v>seq[-2] else 0))
                seq.pop()
    rec(seq,0)
    return cnt
c=[count(n) for n in range(0,13)]
print(c)
def rec_check(c):
    for n in range(0,len(c)-5):
        t=n
        val=(2*t*t+t)*c[n]+(6*t*t+45*t+60)*c[n+1]-(34*t*t+263*t+480)*c[n+2]+(44*t*t+421*t+984)*c[n+3]-(20*t*t+235*t+684)*c[n+4]+(2*t*t+31*t+120)*c[n+5]
        print(n,val)
rec_check(c)
