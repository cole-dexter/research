"""Exact confluent evaluation and triangulation checks for the height-multiplicity theorem."""
from fractions import Fraction
from itertools import combinations
from math import perm


def rank(rows):
    data = [list(map(Fraction,row)) for row in rows]
    pivots = 0
    for k in range(len(data[0])):
        nz = next((i for i in range(pivots,len(data)) if data[i][k]), None)
        if nz is None:
            continue
        data[pivots],data[nz] = data[nz],data[pivots]
        pivot = data[pivots]
        for i in range(pivots+1,len(data)):
            scale = data[i][k] / pivot[k]
            data[i] = [x-scale*y for x,y in zip(data[i],pivot)]
        pivots += 1
    return pivots


def matrices():
    count = 0
    for nodes in ((2,), (1,3), (2,3,5)):
        for multiplicity in (1,2,3):
            for size in range(1,7):
                for powers in combinations(range(7),size):
                    rows = [[perm(e,d)*z**(e-d) if e>=d else 0 for e in powers]
                            for z in nodes for d in range(multiplicity)]
                    assert rank(rows)==min(size,len(rows))
                    count+=1
    return count


def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def tau(points):
    def chain(ordered):
        stack = []
        for p in ordered:
            while len(stack)>1 and orient(stack[-2],stack[-1],p)<=0:
                stack.pop()
            stack.append(p)
        return stack[:-1]
    ordered = sorted(points)
    vertices = chain(ordered)+chain(reversed(ordered))
    edges = list(zip(vertices,vertices[1:]+vertices[:1]))
    inside = sum(all(orient(a,b,p)>0 for a,b in edges) for p in points)
    return len(points)+inside-2


def example(n):
    a = {(x,0) for x in range(n+1)}
    a.update((x,48*n+1) for x in range(-12*n,12*n+1))
    a.update((x,y) for y in (24*n,24*n+1) for x in range(-4*n,4*n+1))
    b = {(x,y) for y in (0,3) for x in range(-n,n+1)}
    b.update((x,y) for y in (1,2) for x in range(1-n,n))
    c = {(x+u,y+v) for x,y in a for u,v in b}
    t,s,total = map(tau,(a,b,c))
    diff = total-t-s
    assert diff>=0 and diff*diff>=4*t*s
    return t,s,total


if __name__ == "__main__":
    print("Exact confluent evaluation ranks:",matrices())
    for n in (2,3,5,8):
        print(n,example(n))
