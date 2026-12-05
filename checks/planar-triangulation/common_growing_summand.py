"""Exact finite checks of the illustrative polygon families. No external packages."""
from itertools import product
def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(points):
    p=sorted(set(points))
    def lower(vals):
        out=[]
        for v in vals:
            while len(out)>=2 and cross(out[-2],out[-1],v)<=0:out.pop()
            out.append(v)
        return out[:-1]
    return lower(p)+lower(p[::-1])
def add(S,T):
    return {(a+c,b+d) for a,b in S for c,d in T}
def scale(k,S):
    return {(k*x,k*y) for x,y in S}
def lattice(vertices):
    p=hull(vertices)
    assert len(p)>=3
    edges=list(zip(p,p[1:]+p[:1]))
    return {(x,y) for x,y in product(range(min(x for x,_ in p),max(x for x,_ in p)+1),
                                      range(min(y for _,y in p),max(y for _,y in p)+1))
            if all(cross(a,b,(x,y))>=0 for a,b in edges)}
def area2(vertices):
    p=hull(vertices)
    return sum(a*d-b*c for (a,b),(c,d) in zip(p,p[1:]+p[:1]))
def main():
    r={(0,0),(0,1),(1,0),(1,1)}
    p={(0,0),(1,1)};q={(0,0),(1,-1)}
    A=lattice(add(scale(2,r),p));B=lattice(add(scale(2,r),q))
    assert add(A,B)==lattice(add(scale(4,r),add(p,q))) # J=0 test, N=4
    for k in range(1,12):
        av=add(scale(k,r),p); bv=add(scale(k,r),q)
        assert area2(av)==area2(bv)==2*k*k+4*k
        assert area2(add(av,bv))-4*area2(av)==4
    print('Incomparable-fan square/diagonal family has J=0, hence every k,l>=2 is covered.')
    for L in range(4,7):
        for D in range(2,8):
            p={(0,0),(L,0),(L,L-1)}
            q={(x,y+D*x) for x,y in p}
            for k,l in ((1,1),(2,3),(3,1)):
                av=scale(k,p);bv=scale(l,q);target=lattice(add(av,bv));actual=add(lattice(av),lattice(bv))
                assert {(1,j) for j in range(1,D)}<=target-actual
    print('Every predicted persistent hole was found in 54 finite dilation tests.')
if __name__=='__main__':main()
