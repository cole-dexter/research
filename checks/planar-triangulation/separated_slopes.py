"""Exact row sums for the separated-slope directional inequality. Coordinates (height, abscissa)."""
from fractions import Fraction
from math import gcd
from random import Random

from balanced_erosion import columns, data, det, edges, hull, require, sub


def gap_data(P,Q):
    a,b=columns(P),columns(Q)
    shape=hull([(i+j,x+y) for i,x in P for j,y in Q]); target=columns(shape)
    pieces={}
    for i,(l,u) in a.items():
        for j,(v,w) in b.items():
            pieces.setdefault(i+j,[]).append((l+v,u+w))
    actual=0
    for spans in pieces.values():
        spans.sort()
        left,right=spans[0]
        for l,u in spans[1:]:
            if l>right+1:
                actual+=right-left+1;left=l
            right=max(right,u)
        actual+=right-left+1
    H=sum(u-l+1 for l,u in target.values())-actual
    M=(data(shape)[0]-data(P)[0]-data(Q)[0])//2
    return a,b,M,H


def energy(P,Q,r,s):
    total=Fraction(0)
    for side in (-1,1):
        changes={}
        for polygon,denom,sign in ((P,r,1),(Q,s,-1)):
            for _,(dy,dx) in edges(polygon):
                if side*dy>0:
                    slope=Fraction(dx,dy)
                    changes[slope]=changes.get(slope,0)+Fraction(sign*abs(dy),denom)
        slopes=sorted(changes);delta=0
        for z,w in zip(slopes,slopes[1:]):
            delta+=changes[z]
            total+=(w-z)*delta**2
    return Fraction(r*s,2)*total


def check(P,Q):
    a,b,M,H=gap_data(P,Q)
    r,s=max(a),max(b)
    require((len(a),len(b))==(r+1,s+1),'occupied levels')
    p=[a[i-1][0]-a[i][1] for i in range(1,r+1)]
    q=[b[j][0]-b[j-1][1] for j in range(1,s+1)]
    require(H==sum(max(0,g+h-1) for g in p for h in q),'actual gaps')
    Wp=a[0][1]-a[r][0];Wq=b[s][1]-b[0][0]
    require(M==s*Wp+r*Wq,'actual mixed area')
    for S,rows,height,width,steps in [(P,a,r,Wp,p),(Q,b,s,Wq,q)]:
        volume=data(S)[0]
        widths=[u-l for l,u in rows.values()]
        loss=volume-(2*sum(widths)-widths[0]-widths[-1])
        length=sum(gcd(*v) for _,v in edges(S) if v[0])
        require(loss==2*height-length,'twice the rounding loss')
        require(width-max(widths)>=sum(max(0,g) for g in steps),'total projected gaps')
    areaP,areaQ=Fraction(data(P)[0],2),Fraction(data(Q)[0],2)
    budget=M-Fraction(s,r)*areaP-Fraction(r,s)*areaQ
    require(energy(P,Q,r,s)==budget,'slope distribution identity')
    require(budget>=H,'directional conjecture')
    rectangles=areaP==r*Wp and areaQ==s*Wq
    require((budget==H)==rectangles,'equality')
    return H,budget


def random_polygon(rng, rising):
    r,w=rng.randrange(1,9),rng.randrange(1,9)
    pts=[(0,0),(r,w)] if rising else [(0,w),(r,0)]
    for _ in range(rng.randrange(1,9)):
        pts.append((rng.randrange(r+1),rng.randrange(w+1)))
    return hull(pts)


def main():
    rng=Random(12202);cases=0;with_holes=0
    while cases<800:
        P,Q=random_polygon(rng,False),random_polygon(rng,True)
        if min(len(P),len(Q))<3: continue
        if any(len(columns(Z))!=max(y for y,x in Z)+1 for Z in (P,Q)): continue
        holes,_=check(P,Q);cases+=1;with_holes+=bool(holes)
    rect=hull([(0,0),(2,0),(2,5),(0,5)])
    require(check(rect,rect)==(0,0),'rectangle equality')
    P=hull([(0,0),(700,0),(700,301),(0,1)])
    Q=hull([(0,0),(21,198),(21,203),(0,5)])
    require(all(det(v,sub((y+500,x+1),u))>0 for y,x in Q for u,v in edges(P)),'nested')
    shear=lambda Z:hull([(y,x-y) for y,x in Z])
    require(check(shear(P),shear(Q))==(306,135450),'nested example')
    for q in range(3,26):
        r=2*q-1
        Q=hull([(0,0),(q-1,0),(r,1),(q,1)])
        P=hull([(y,-x) for y,x in Q]);require(check(P,Q)==(1,2*q),'synchronous split')
        a,b=columns(P),columns(Q)
        represented={x+u for i in range(r+1) for x in range(a[i][0],a[i][1]+1)
                                 for u in range(b[r-i][0],b[r-i][1]+1)}
        require(represented=={-1,1},'middle row')
        triangle=hull([(0,0),(r-1,-1),(r,-1)]);square=hull([(0,0),(1,0),(1,1),(0,1)])
        _,_,mixed,holes=gap_data(triangle,square)
        require((mixed,holes)==(r+1,r-3),'skipped heights obstruction')
    for _ in range(75):
        P,Q=random_polygon(rng,True),random_polygon(rng,True)
        if min(len(P),len(Q))<3:continue
        r=max(y for y,x in P);s=max(y for y,x in Q)
        M=sum(max(-det(v,z) for z in Q) for _,v in edges(P))
        require(energy(P,Q,r,s)==M-Fraction(s*data(P)[0],2*r)-Fraction(r*data(Q)[0],2*s),
                'interleaved slope distribution identity')
    print(f'{cases} separated pairs ({with_holes} with holes), equality and mixed-area identities passed')
    print('Nested example: 306 actual holes, directional budget 135450')
    print('Local and skipped-level obstructions checked at 23 sizes each')


if __name__=='__main__':
    main()
