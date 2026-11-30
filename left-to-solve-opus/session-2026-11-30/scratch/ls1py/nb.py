import itertools, sys
def terms_through(m):
    return (m-1) + sum(1 for r in range(m+1) if 3*2**r <= m)
def entry(j):
    m=2
    while not (j+1 <= terms_through(m)): m+=1
    return m
def proposed(d):
    return 4 + sum(entry(j) for j in range(d-2))
print([proposed(d) for d in range(2,12)])
print([entry(j) for j in range(15)])
