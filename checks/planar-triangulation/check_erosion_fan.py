"""Exact example for the planar lattice erosion estimate. Python 3 standard library."""
from math import gcd

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def minus(a,b):
    return a[0]-b[0], a[1]-b[1]

def hull(points):
    points=sorted(set(points))
    def lower(seq):
        vertices=[]
        for point in seq:
            while len(vertices)>1 and det(minus(vertices[-1],vertices[-2]),minus(point,vertices[-2]))<=0:
                vertices.pop()
            vertices.append(point)
        return vertices[:-1]
    return lower(points)+lower(reversed(points))

def edges(poly):
    return [(p,minus(poly[(j+1)%len(poly)],p)) for j,p in enumerate(poly)]

def area(poly):
    return sum(det(p,edge) for p,edge in edges(poly))

def boundary(poly):
    return sum(gcd(*edge) for _,edge in edges(poly))

def inside(poly,p):
    return all(det(edge,minus(p,v))>=0 for v,edge in edges(poly))

def bbox_points(poly):
    xs,ys=zip(*poly)
    return ((x,y) for x in range(min(xs),max(xs)+1) for y in range(min(ys),max(ys)+1))

def bezout(a,b):
    if b==0:
        return (1 if a>0 else -1),0
    q,r=divmod(a,b)
    x,y=bezout(b,r)
    return y,x-q*y

def regular_cone(a,b):
    """Output a, then the intermediate rays; the endpoint b is omitted."""
    D=det(a,b)
    if D==1:
        return [a]
    x,y=bezout(*a)
    c=(-y,x)
    j=-(det(c,b)//D)
    c=(c[0]+j*a[0],c[1]+j*a[1])
    if det(a,c)!=1 or not 0<det(c,b)<D:
        raise ArithmeticError('regular subdivision invariant')
    return [a]+regular_cone(c,b)

def normal_fan(poly):
    normals=[(dy//gcd(dx,dy),-dx//gcd(dx,dy)) for _,(dx,dy) in edges(poly)]
    return [u for i,a in enumerate(normals) for u in regular_cone(a,normals[(i+1)%len(normals)])]

def check():
    Q=[(0,0),(1,0),(2,31)]
    P=[(0,0),(7,1),(13,218)]
    # 0 belongs to Q so the finitely many possible translation vectors belong to P.
    Psites=[p for p in bbox_points(P) if inside(P,p)]
    Qsites=[q for q in bbox_points(Q) if inside(Q,q)]
    translations=[u for u in Psites if all(inside(P,(u[0]+q[0],u[1]+q[1])) for q in Q)]
    K=hull(translations)
    QK=hull((k[0]+q[0],k[1]+q[1]) for k in K for q in Q)
    t,T,R=area(Q),area(P),area(K)
    n,m,e=len(Psites),len(Qsites),len(translations)
    # Work with twice the mixed area to check the polarization formula directly.
    M2=area(QK)-t-R
    b,bK,bP=boundary(Q),boundary(K),boundary(P)
    h=n-(area(QK)+boundary(QK)+2)//2
    rays=normal_fan(Q)
    L2=sum(2-det(rays[i-1],rays[(i+1)%len(rays)]) for i in range(len(rays)))
    G=b*b-t*L2
    E=(n+m-3-e)**2-t*T
    if not (2*n==T+bP+2 and 2*e==R+bK+2 and len(rays)==37 and L2==-25
            and E==14106 and G==784 and
            4*E==(M2*M2-4*t*R)+4*(b-2+h)**2+4*M2*(b-2+h)+4*t*(b+bP-4-bK)):
        raise ArithmeticError('example verification failed')
    # Max(A,0)^2 <= B checks A <= sqrt(B) when B>=0; M2=2M.
    H4=M2*M2-4*t*R
    if max(2*t*bK-b*M2,0)**2>G*H4:
        raise ArithmeticError('fan bound failed')
    print(f'Q area2={t} boundary={b} points={m}; P area2={T} boundary={bP} points={n}')
    print(f'fan rays={len(rays)} virtual square={L2} G={G}')
    print(f'erosion points={e} K area2={R} K boundary={bK} 2M={M2} missing points={h}')
    print(f'left side={n+m-3-e} squared surplus={E}')
if __name__=='__main__':
    check()
