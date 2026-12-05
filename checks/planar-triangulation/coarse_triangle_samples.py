"""Check barycentric matching, boundary rows, and physical lattice sums, with integers."""
from itertools import product
from random import Random


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def triples(n):
    for x in range(n+1):
        for y in range(n-x+1):
            yield x,y,n-x-y


def residues(u,v):
    d=u[0]*v[1]-u[1]*v[0]
    require(d>0,"orientation")
    basis=[(u[1]-v[1],v[1],-u[1]),(v[0]-u[0],-v[0],u[0])]
    group={(0,0,0)}
    todo=list(group)
    while todo:
        x=todo.pop()
        for b in basis:
            y=tuple((z+w)%d for z,w in zip(x,b))
            if y not in group:
                group.add(y)
                todo.append(y)
    require(len(group)==d,"residue index")
    return d,group


def check_matching(d,G):
    J=sorted(x for x in G if sum(x)==d and min(x)>0)
    K=sorted(x for x in G if sum(x)==2*d)
    require(len(J)==len(K),"paired counts")
    assignments={}
    def augment(x,seen):
        for y in K:
            if y in seen or any(q>p for q,p in zip(x,y)):
                continue
            seen.add(y)
            if y not in assignments or augment(assignments[y],seen):
                assignments[y]=x
                return True
        return False
    for x in J:
        require(augment(x,set()),"Hall matching")
    require(set(assignments)==set(K),"matching covers every interior degree-two residue")


def sites(h,d,G):
    return {tuple(d*x+a for x,a in zip(n,alpha)) for alpha in G
            for n in triples(h-sum(alpha)//d)}


def sums(A,B):
    return {(x+u,y+v,z+w) for x,y,z in A for u,v,w in B}


def loss(full,subset):
    return sum(2 if min(x)>0 else 1 for x in full-subset)


def trapezoid_loss(X,length):
    return sum(1 if j in (0,length) else 2 for j in range(length+1) if j not in X)


def intervals(n):
    for mask in range(1<<(n+1)):
        yield {i for i in range(n+1) if mask & (1<<i)}


def grow(X):
    return X | {i+1 for i in X}


def rows():
    count=0
    for l in range(3,8):
        r,s=l-1,l-2
        for X in intervals(r):
            A=grow(X)|{0,r+1}
            for Y in intervals(s):
                B=grow(Y)|X
                old=trapezoid_loss(X,r)+trapezoid_loss(Y,s)
                new=trapezoid_loss(A,r+1)+trapezoid_loss(B,s+1)
                require(l*new<=(l+1)*old,"matched boundary row")
                count+=1
            for W,ends in [(1,(1,1)),(2,(1,2)),(2,(2,1))]:
                old=2*W*sum(i not in X for i in range(1,r))
                old+=ends[0]*(0 not in X)+ends[1]*(r not in X)
                new=2*W*sum(i not in A for i in range(1,r+1))
                require(l*new<=(l+1)*old,"boundary-residue row")
    return count


def physical_polygon_check():
    # Convex quadrilateral with triangles OUV and OVW, U=(2,0), V=(3,4), W=(0,3).
    p=[(0,0),(2,0),(3,4),(0,3)]
    def pointsets(h):
        vertices=[(h*x,h*y) for x,y in p]
        full=set()
        boundary=set()
        for x in range(3*h+1):
            for y in range(4*h+1):
                sides=[(v[0]-u[0])*(y-u[1])-(v[1]-u[1])*(x-u[0])
                       for u,v in zip(vertices,vertices[1:]+vertices[:1])]
                if min(sides)>=0:
                    full.add((x,y))
                    if min(sides)==0:
                        boundary.add((x,y))
        return full,boundary,set(vertices)
    A,_,_=pointsets(1)
    Bfull,Bedge,Bvertices=pointsets(2)
    Cfull,Cedge,_=pointsets(3)
    B=Bvertices|{(x,y) for x,y in Bfull-Bedge if (x+2*y)%4==1}
    C={(x+u,y+v) for x,y in A for u,v in B}
    db=sum(1 if z in Bedge else 2 for z in Bfull-B)
    dc=sum(1 if z in Cedge else 2 for z in Cfull-C)
    require(0<dc and 2*dc<=3*db,"actual sparse quadrilateral")
    return len(A),len(B),len(C),db,dc


def main():
    groups=0
    for width in range(1,7):
        for height in range(1,8):
            for skew in range(height):
                d,G=residues((width,0),(skew,height))
                check_matching(d,G)
                groups+=1
    rng=Random(245)
    counts=[0,0]
    for u,v in [((1,0),(0,1)),((1,0),(1,2)),((2,1),(1,2)),
                ((3,0),(1,2)),((2,1),(1,6)),((3,0),(2,5))]:
        d,G=residues(u,v)
        for l in (2,3,4,5):
            for k in ([1] if l==2 else [1,2,3]):
                A=sites(k,d,G)
                Bfull=sites(l,d,G)
                Cfull=sites(l+k,d,G)
                must={x for x in Bfull if x.count(0)==2}
                if l>=3:
                    must|={tuple(d*z for z in n) for n in triples(l) if min(n)>0}
                optional=sorted(Bfull-must)
                if l==2 and len(optional)<=9:
                    cases=({p for p,take in zip(optional,mask) if take}
                           for mask in product((0,1),repeat=len(optional)))
                else:
                    cases=({p for p in optional if rng.randrange(5)<j%5} for j in range(15))
                for extra in cases:
                    B=must|extra
                    C=sums(A,B)
                    require(l*loss(Cfull,C)<=(l+k)*loss(Bfull,B),"actual triangular sum")
                    counts[l!=2]+=1
    print(groups,"residue groups with perfect matchings;",rows(),"matched side occupancy pairs")
    print("Actual triangular sumsets:",counts[0],"twice-sized,",counts[1],"interior coarse samples")
    print("Quadrilateral |A|, |B|, |A+B|, input/output weighted deficits:",physical_polygon_check())


if __name__=="__main__":
    main()
