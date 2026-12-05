"""Exact checks of the simultaneous containment example and sharp rank family."""
from itertools import combinations, product
from math import gcd
from pathlib import Path
from runpy import run_path

triangles = run_path(str(Path(__file__).with_name("height_multiplicity.py")))["tau"]


def dot(v, x):
    return v[0]*x[0]+v[1]*x[1]


def inclusion_facets(a, q, j):
    # Projection orders can change only along rays normal to pair differences in A.
    # Include the facet rays of Q as well, so both support functions are linear
    # between successive rays. Checking them all tests actual containment.
    rays = set()
    for support in (a,q):
        for (x,y),(u,v) in combinations(support,2):
            n = (x-u,y-v)
            g = gcd(*n)
            p = (n[1]//g,-n[0]//g)
            rays.add(p)
            rays.add((-p[0],-p[1]))
    return [(r, sum(sorted((dot(r,z) for z in a),reverse=True)[:j])
                -j*max(dot(r,z) for z in q)) for r in rays]


def sharp(e):
    # The theoretical proof works for all M>e^2+4e of this parity.
    m=e*e+4*e+1
    if (m+e-1)%2:
        m+=1
    w,h=m+e-1,2
    a=list(product(range(w+1),range(h+1)))+[(w//2,-1),(w//2,h+1)]
    q=list(product((0,m),(0,h)))
    for j in range(1,e+1):
        facets=inclusion_facets(a,q,j)
        actual={(u,v) for u,v in product(range(j*(e-1)+1),(-1,0,1))
                if all(dot(r,(u,v))<=offset for r,offset in facets)}
        c=j*(j-1)//2
        expected={(u,0) for u in range(c,j*(e-1)-c+1)}
        assert actual==expected and len(actual)==1+j*(e-j)
    return e


def joint(k):
    n=1000*k
    a={(0,0),(6*n,0),(0,6*n)}
    a.update((2*n+x,2*n+y) for x,y in product(range(-10*k,10*k+1),repeat=2))
    q={(100*k,1900*k),(3700*k,100*k),(1900*k,3700*k)}
    b=q|{(1900*k+x,1900*k+y) for x,y in product(range(-k,k+1),repeat=2)}
    def uv(point):
        x,y=point
        return (2*x+y-6*n,x+2*y-6*n)
    def radius(point):
        u,v=point
        return max(abs(u),abs(v),abs(u-v))
    hull_vertices = [(0,0),(6*n,0),(0,6*n),(2*n,2*n)]
    two_midpoints={(u[0]+v[0],u[1]+v[1])
                   for u,v in combinations(map(uv,hull_vertices),2)}
    assert two_midpoints=={(6*n,0),(0,6*n),(6*n,6*n),(-6*n,0),(0,-6*n),(-6*n,-6*n)}
    # Max over all distinct pairs is the top-two sum in one of six directions.
    uv_a=list(map(uv,a))
    six=[(1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)]
    double_radius=max(sum(sorted([dot(r,z) for z in uv_a],reverse=True)[:2]) for r in six)
    assert double_radius<=6030*k
    q_values=list(map(uv,q))
    assert max(radius((u[0]-v[0],u[1]-v[1])) for u,v in combinations(q_values,2))==5400*k
    min_u=min(u for u,v in q_values)
    max_v=max(v for u,v in q_values)
    max_uv=max(u-v for u,v in q_values)
    assert max_uv-min_u+max_v==10800*k
    assert 3*double_radius < 2*(max_uv-min_u+max_v)
    c={(x+u,y+v) for x,y in a for u,v in b}
    t,s,total=map(triangles,(a,b,c))
    assert total-t-s>=0 and (total-t-s)**2>=4*t*s
    return t,s,total


if __name__=="__main__":
    print("Sharp rank identities for e =",[sharp(e) for e in range(2,7)])
    for k in (1,2):
        print("Joint obstruction, k =",k,"triangle counts",joint(k))
