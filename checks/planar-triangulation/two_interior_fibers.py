"""Exact checks for a chosen chord of the two-interior-site family."""
from itertools import pairwise
from math import gcd

def turn(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def hull(points):
    def chain(points):
        result=[]
        for point in points:
            while len(result)>=2 and turn(*result[-2:],point)<=0:
                result.pop()
            result.append(point)
        return result[:-1]
    points=sorted(points)
    return chain(points)+chain(reversed(points))

def area2(vertices):
    return sum(p[0]*q[1]-q[0]*p[1] for p,q in pairwise(vertices+vertices[:1]))

def interior(p,h):
    return all(turn(a,b,p)>0 for a,b in pairwise(h+h[:1]))

def compress(points):
    lengths={}
    for _,height in points:
        lengths[height]=lengths.get(height,0)+1
    return lengths

def sum_rows(fibers,other):
    sums={}
    for y,count in fibers.items():
        for z,size in other.items():
            sums[y+z]=max(sums.get(y+z,0),count+size-1)
    return sums

def union_rows(fibers,other):
    return {h:max(fibers.get(h,0),other.get(h,0)) for h in fibers.keys()|other.keys()}

def check_model(H,m):
    # Every row starts at x=0. The top and bottom bounding sides of mQ
    # yield the cross-sectional radii below, for each integer height.
    S={y:1+min(y,(m*H-y)//(H-1)) for y in range(m*H+1)}
    L=10*m*H
    E={-2*L:1,-L:1,2*L:1}
    U=union_rows(S,E)
    D={y:1+int(y==1) for y in range(H+1)}
    R={2:1,3:1}
    total=sum_rows(U,D)
    inside=union_rows(sum_rows(S,D),sum_rows(E,R))
    assert inside==union_rows(sum_rows(S,D),sum_rows(U,R))
    assert min(total)<min(inside)<=max(inside)<max(total)
    assert all(total[h]>=v for h,v in inside.items())
    mass=sum(S.values())
    # Pick's theorem for the width-one triangle with H+2 boundary sites.
    assert 2*mass==H*m*m+(H+2)*m+2
    tau=2*mass+1
    gain=sum(total.values())+sum(inside.values())-2*mass-3
    k=H+2
    return gain-k<0 or (gain-k)**2<4*k*tau,gain

def main():
    shell=[sum(1 for x in range(-6,7) for y in range(-6,7)
               if abs(x)+abs(y)==s and gcd(x,y)==1) for s in range(1,7)]
    assert shell==[4,4,8,8,16,8]
    assert sum(shell)==48 and sum(i*j for i,j in enumerate(shell,1))==196
    assert 7*51-154<=4*51 and 7*52-154>4*52
    for H in range(5,61):
        B={(t*(H-t) if t not in (2,3) else 1,t) for t in range(H+1)}|{(0,1)}
        h=hull(B)
        marked={p for p in B if interior(p,h)}
        assert marked=={(1,2),(1,3)}
        D=compress(B)
        assert D=={t:1+int(t==1) for t in range(H+1)}
        assert area2(hull([(x,t) for t,c in D.items() for x in range(c)]))==H
    for H in (5,9,17,49):
        values=[(m,*check_model(H,m)) for m in (1,4,16,64,256)]
        assert values[-1][1]
        print('height',H,'(scale, violates relaxed target, gain)',values)
    print('All integer hull, model, and perimeter checks passed.')
if __name__=='__main__':
    main()
