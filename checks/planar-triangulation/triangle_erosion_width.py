"""Exact horizontal intervals of triangular erosions, including all cutoff proof cases."""
from collections import Counter
from fractions import Fraction as F
from itertools import pairwise, permutations
from math import ceil, floor, gcd
from random import Random


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def cross(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def edges(p):
    return pairwise([*p, p[0]])


def boundary(p):
    return sum(gcd(abs(x-u), abs(y-v)) for (x,y),(u,v) in edges(p))


def chord(p, height):
    xs = []
    for (x,y), (u,v) in edges(p):
        if y == v:
            if height == y:
                xs.extend([F(x), F(u)])
        elif min(y,v) <= height <= max(y,v):
            xs.append(x + F((height-y)*(u-x), v-y))
    return min(xs), max(xs)


def real_and_integral_fibres(p, q):
    W = max(y for x,y in p) - max(y for x,y in q)
    lengths, entries = [], 0
    for j in range(W+1):
        left, right = [], []
        for x,y in q:
            lo, hi = chord(p, y+j)
            left.append(lo-x)
            right.append(hi-x)
        lo,hi = max(left),min(right)
        lengths.append(max(0,hi-lo))
        entries += max(0,floor(hi)-ceil(lo)+1)
    return lengths,entries


def below_square_gap(value,T,t):
    difference = T+t-value
    return difference >= 0 and difference*difference >= 4*T*t


def check(p,q,check_actual=False):
    p = sorted(p, key=lambda a: (a[1],a[0]))
    q = sorted(q, key=lambda a: (a[1],a[0]))
    T,t = abs(cross(*p)),abs(cross(*q))
    require(p[0][1] == q[0][1] == 0, "parameterization")
    r,w = p[1][1],p[2][1]
    s,u = q[1][1],q[2][1]
    H,K = F(T,w),F(t,u)
    W,L = w-u,H-K
    require(W>0 and L>=0, "widths and largest chords")
    lengths,e = real_and_integral_fibres(p,q)
    S = 2*sum(lengths)
    Bh = (H if r in (0,w) else 0) + (K if s in (0,u) else 0)
    peak = max(0,min(W,r-s))
    for j,ell in enumerate(lengths):
        ramp = L if j==peak else L*(F(j,peak) if j<peak else F(W-j,W-peak))
        require(ell<=ramp, "integer-peak majorant")
    require(S<=W*L+Bh and 2*e<=S+2*(W+1), "section and interval counts")
    U,D = F(u,w),K/H
    if abs(D-U) >= F(1,8*w*w):
        case="different chord ratios"
    elif s in (0,u):
        case="smaller horizontal side"
    elif r in (0,w):
        case="larger horizontal side"
    elif peak in (0,W):
        case="clipped peak"
    elif s*w!=r*u:
        case="unequal height ratios"
    elif cross(*p)*cross(*q)>0:
        case="positive spectrum"
        require(s*w==r*u and u>0 and t>0, "positive vertical eigenvalue and determinant")
    else:
        case="opposite orientation"
        require(lengths[peak]<=max(0,(1-U)*H-K), "opposite peak width")
    if case!="positive spectrum":
        require(below_square_gap(S-Bh+F(T,256*w**4),T,t), "uniform directional gain")
    if check_actual:
        require(T>=1024*w**5, "area cutoff")
        require(below_square_gap(2*e+2-boundary(p)-boundary(q),T,t), "actual erosion test")
    return case


def triangle(w,r,H,offset=0,shear=0):
    return [(offset,0),(offset+shear*r+H,r),(offset+shear*w,w)]


def stretch(p,factor):
    return [(x*factor,y) for x,y in p]


def main():
    counts=Counter()
    random=Random(6751)
    for _ in range(500):
        w=random.randrange(3,23)
        u=random.randrange(1,w)
        r,s=random.randrange(w+1),random.randrange(u+1)
        H=random.randrange(1,75)
        K=random.randrange(1,H+1)
        p=triangle(w,r,H)
        q=triangle(u,s,random.choice([-K,K]),shear=random.randrange(-2,3))
        counts[check(p,q)]+=1

    stretched=0
    for w in (6,8,10,12):
        u=w//2
        H,K=30,15
        for r in range(w+1):
            for s in range(u+1):
                p=triangle(w,r,H)
                for side in (-1,1):
                    q=triangle(u,s,side*K)
                    case=check(p,q)
                    counts[case]+=1
                    factor=ceil(F(1024*w**5,w*H))
                    check(stretch(p,factor),stretch(q,factor),True)
                    stretched+=1
    p=[(0,0),(-1,14),(-13,27)]
    q=[(0,9),(-1,7),(5,0)]
    lengths,_=real_and_integral_fibres(p,q)
    require(sum(lengths)==F(13472,2457),"unrelated triangles' actual real sections")
    require(all((u-x)*(d-b)!=(v-y)*(c-a)
                for (x,y),(u,v) in edges(p) for (a,b),(c,d) in edges(q)),"no parallel edges")
    differences=[[(x-u,y-v) for (x,y),(u,v) in zip(p,order)] for order in permutations(q)]
    require(sorted(abs(cross(*d)) for d in differences)==[102,115,119,146,160,288],"six areas")
    require(all(len({y for x,y in d})==3 for d in [p,q,*differences]),"horizontal-edge exclusion")
    require(len(counts)==7,"all proof cases exercised")
    print("Exact interval checks",sum(counts.values()),dict(sorted(counts.items())))
    print("Width cutoff and actual lattice erosion verified after horizontal stretching:",stretched)


if __name__=="__main__":
    main()
