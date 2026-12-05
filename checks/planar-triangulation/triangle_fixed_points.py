"""Integer checks of triangular erosions, correspondence triangles and actual mixed gains."""
from itertools import permutations
from math import gcd
from random import Random

from balanced_erosion import columns, data, det, edges, hull, require, shifts, sub


def signed_area(P):
    return det(sub(P[1],P[0]),sub(P[2],P[0]))


def sites(P):
    return {(x,y) for x,(low,high) in columns(P).items() for y in range(low,high+1)}


def le_gap(value,T,t):
    rhs=T+t-value
    return rhs>=0 and rhs*rhs>=4*T*t


def check(P,Q,actual=True):
    P,Q=hull(P),hull(Q)
    T,a,n=data(P);t,b,m=data(Q)
    require(T>t and len(P)==len(Q)==3,'proper triangular inputs')
    E=shifts(P,Q);e=len(E)
    if e==0:
        return 'empty',0,0,0
    if len(hull(E))<3:
        if e>1:
            raw=sub(max(E),min(E));k=gcd(*raw);v=tuple(x//k for x in raw)
            W=max(det(v,p) for p in P)-min(det(v,p) for p in P)
            w=max(det(v,q) for q in Q)-min(det(v,q) for q in Q)
            require(e==k+1 and T*w-t*W>=k*w*W,'width and maximum section')
            require(le_gap((W-w)*k,T,t),'Cauchy')
            require((W-w)*k>2*e+2-a-b,'integer margin')
        require(le_gap(2*e+2-a-b,T,t),'collinear criterion')
        case='line'
    else:
        case='thick'
    A,B=sites(P),sites(Q)
    missing=0
    if actual:
        sums={(x+u,y+v) for x,y in A for u,v in B}
        geometric=hull([(x+u,y+v) for x,y in P for u,v in Q]);missing=data(geometric)[2]-len(sums)
        if le_gap(2*e+2-a-b,T,t):
            gain=len(sums)-n-m+1;require(gain>=0 and gain*gain>=T*t,'actual source sign')
    if case=='line':return case,e,missing,0
    positive=False;band=False
    for q in permutations(Q):
        D=[sub(p,z) for p,z in zip(P,q)]
        Td=signed_area(D);t_oriented=signed_area(q); tr=T+t_oriented-Td
        require(Td>0,'strict contraction determinant')
        ds=[sub(D[(i+1)%3],D[i]) for i in range(3)]
        aligned=[i for i in range(3) if not det(sub(P[(i+1)%3],P[i]),sub(q[(i+1)%3],q[i]))]
        require(E<=sites(hull(D)),'fixed points')
        for z in E-set(D):
            for i in range(3):
                if det(ds[i],sub(z,D[i]))==0:require(i in aligned,'boundary correspondence')
        if len(E&set(D))==3:
            require(hull([(x+u,y+v) for x,y in D for u,v in Q])==P,'all vertices imply Minkowski identity')
            require(all(any(det(x,y)==0 for _,y in edges(Q)) for _,x in edges(P)), 'matching normals')
            continue
        bd=sum(gcd(*v) for v in ds)
        bound=Td-bd+8-a-b+2*sum(gcd(*ds[i])-1 for i in aligned)
        require(2*e+2-a-b<=bound,'integer boundary bound')
        disc=tr*tr-4*T*t_oriented
        if t_oriented>0 and tr>0 and disc>=0:
            require(bound<=Td-1-len(aligned) and le_gap(Td,T,t),'positive real spectrum')
            positive=True
        if t_oriented>0 and disc<0 and le_gap(bound,T,t):
            require(not aligned and tr+a+b+bd-8>=0 and (tr+a+b+bd-8)**2>=4*T*t,'complex band')
            band=True
    return case,e,missing,int(positive)+2*int(band)


def main():
    rng=Random(63);counts={};positive=band=0
    for _ in range(3000):
        P=hull([(rng.randrange(19),rng.randrange(19)) for i in range(3)])
        Q=hull([(rng.randrange(11),rng.randrange(11)) for i in range(3)])
        if min(len(P),len(Q))<3 or signed_area(P)<=signed_area(Q):continue
        case,_,_,types=check(P,Q);counts[case]=counts.get(case,0)+1;positive+=types%2;band+=types//2
    P=[(0,0),(12,-1),(-1,17)];Q=[(0,0),(6,0),(2,8)]
    case,e,holes,types=check(P,Q)
    require((case,e,holes,types%2)==('thick',13,1,1),'nonparallel example')
    A,B=sites(hull(P)),sites(hull(Q));sums={(x+u,y+v) for x,y in A for u,v in B}
    require(sites(hull(sums))-sums=={(0,16)},'identity of missing example site')
    P=[(0,0),(12,0),(0,12)];Q=[(0,0),(-4,1),(1,-5)]
    differences=[[sub(p,z) for p,z in zip(P,q)] for q in permutations(Q)]
    areas=sorted(signed_area(D) for D in differences)
    require(data(hull(P))[1]==36 and data(hull(Q))[1]==3,'input boundary counts')
    require(all(data(hull(D))[1]==3 for D in differences),'six boundary counts')
    require(all(det(u,v)!=0 for _,u in edges(P) for _,v in edges(Q)),'no matched parallel edges')
    require(areas==[101,103,115,125,149,271] and not le_gap(areas[0],144,19), 'six estimates')
    print(f'{counts}; {positive} thick pairs with positive spectrum, {band} with certified nonreal correspondence')
    print('Nonparallel example: 13 shifts, one missing sum at (0,16). Six-area obstruction verified.')


if __name__=='__main__':
    main()
