"""Exact checks of positive homothetic lattice sums for k < ell.

Run: python3 -I checks/planar-triangulation/larger_interior_smaller_arbitrary.py
The polygon, sumset and orientation calculations use only Python integers
and fractions. The input hulls both retain their vertices.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cross(u, v):
    return u[0]*v[1] - u[1]*v[0]


def subtract(u, v):
    return u[0]-v[0], u[1]-v[1]


def turn(a, b, c):
    return cross(subtract(b, a), subtract(c, a))


def scale(poly, t):
    return tuple((t*x,t*y) for x,y in poly)


def edges(poly):
    return zip(poly, poly[1:]+poly[:1])


def locations(poly):
    """A map from each actual lattice site to its strict-interior indicator."""
    xs, ys = zip(*poly)
    out = {}
    for p in product(range(min(xs),max(xs)+1),range(min(ys),max(ys)+1)):
        values = [turn(a,b,p) for a,b in edges(poly)]
        if min(values)>=0:
            out[p] = min(values)>0
    return out


def bary(tri, z, t):
    a,b,c = tri
    den = turn(a,b,c)
    u = (z[0]-t*a[0],z[1]-t*a[1])
    v = Fraction(cross(u,subtract(c,a)),den)
    w = Fraction(cross(subtract(b,a),u),den)
    return t-v-w, v, w


def cart(tri, coefficients):
    value = tuple(sum(a*v[j] for a,v in zip(coefficients,tri)) for j in range(2))
    require(all(int(c)==c for c in value), "image outside the lattice")
    return tuple(map(int,value))


def greedy(cap, total):
    shifts=[]
    for _ in range(3):
        take=min(cap,total)
        shifts.append(take)
        total-=take
    require(total==0 and min(shifts)>=0, "invalid fractional shift budget")
    return shifts


def assignment(coords, k, ell):
    g=ell-k
    frac=[c%1 for c in coords]
    hit=[int(a>0) for a in frac]
    e=sum(h-a for h,a in zip(hit,frac))
    require(e in (0,1,2), "fractional class")
    e=int(e)
    p=[(k-c)//1 for c in coords]
    require(min(p)>=0 and sum(p)==k-g-e, "complement coordinates")
    if e:
        shifts=greedy(g+e-2,g+2*e-3)
        a=[frac[j]+p[(j+1)%3]+1-hit[j]+shifts[j] for j in range(3)]
        b=[g+e-1+p[(j+2)%3]-shifts[j] for j in range(3)]
        require(min(a)>0 and min(b)>=1, "fractional images must be interior")
        mode=f"fractional e={e}"
    else:
        if k==g:
            require(all(c==k for c in coords), "isolated center")
            return None
        q=[p[(j+1)%3] for j in range(3)]
        if min(q)>0:
            i=0
        else:
            starts=[j for j in range(3) if q[j]==0 and q[(j+2)%3]>0]
            require(len(starts)==1, "ambiguous cyclic cut")
            i=(starts[0]+1)%3
        a=[q[j]+g*int(i==j) for j in range(3)]
        b=[g+q[(j+1)%3]-g*int(i==j) for j in range(3)]
        require(min(a)>=0 and min(b)>0, "integral images outside tile")
        mode="integral"
    require(all(x+y==z for x,y,z in zip(a,b,coords)), "coordinate split")
    require(sum(a)==k and sum(b)==ell, "incorrect scaled images")
    return a,b,mode


class Geometry:
    def __init__(self, poly, k, ell):
        self.poly=tuple(poly)
        self.k,self.ell=k,ell
        require(0<k<ell and all(turn(poly[i-1],poly[i],poly[(i+1)%len(poly)])>0
                                for i in range(len(poly))), "invalid convex input")
        self.vol=sum(cross(a,b) for a,b in edges(self.poly))
        self.p,self.q,self.r=(locations(scale(self.poly,t)) for t in (k,ell,k+ell))
        self.triangles=[(poly[0],poly[j],poly[j+1]) for j in range(1,len(poly)-1)]
        self.vertices_a=set(scale(self.poly,k))
        self.vertices_b=set(scale(self.poly,ell))
        self.inner_b={v for v,inner in self.q.items() if inner}
        small_polygon = scale(self.poly, k)
        self.seam_sites = {
            point for point, inside in self.p.items() if inside
            and any(turn(small_polygon[0], vertex, point) == 0
                    for vertex in small_polygon[2:-1])
        }
        self.per_edge=[]
        for va,vb in edges(self.poly):
            edge_sets=[]
            for t,sites in ((k,self.p),(ell,self.q),(k+ell,self.r)):
                a,b=scale((va,vb),t)
                edge_sets.append({z for z in sites if turn(a,b,z)==0})
            self.per_edge.append(edge_sets)
        self.slots={}
        for z,inner in self.r.items():
            if not inner: continue
            matches=[]
            for ti,tri in enumerate(self.triangles):
                coords=bary(tri,z,k+ell)
                if min(coords)>0 and max(coords)<=k:
                    matches.append((ti,coords))
            if matches:
                require(len(matches)==1, "not in a unique open output tile")
                ti, coords=matches[0]
                self.slots[z]=(ti,coords,assignment(coords,k,ell))

    @staticmethod
    def tau(subset, location):
        return len(subset)+sum(location[z] for z in subset)-2

    def check(self,A,B,stats):
        k,ell=self.k,self.ell
        require(self.vertices_a<=A<=self.p.keys() and self.vertices_b|self.inner_b<=B<=self.q.keys(),
                "wrong support")
        sums={(x+u,y+v) for x,y in A for u,v in B}
        holes=self.r.keys()-sums
        inner={z for z in holes if self.r[z]}
        exterior=holes-inner
        for ap,bp,cp in self.per_edge:
            require(len(cp&exterior)<=len(ap-A)+len(bp-B), "output edge allowance")
        a_def=k*k*self.vol-self.tau(A,self.p)
        b_def=ell*ell*self.vol-self.tau(B,self.q)
        require(a_def==sum(1+v for z,v in self.p.items() if z not in A)
                and b_def==len(self.q.keys()-B), "input deficit")
        out_def=(k+ell)**2*self.vol-self.tau(sums,self.r)
        require(out_def==len(exterior)+2*len(inner), "output deficit")
        if ell != 2*k:
            missing_interior = {point for point, inside in self.p.items() if inside and point not in A}
            on_seams = len(missing_interior & self.seam_sites)
            in_tiles = len(missing_interior) - on_seams
            missing_edges = len(self.p.keys()-A) - len(missing_interior)
            require(len(inner) <= in_tiles + min(2*on_seams + missing_edges, b_def),
                    "refined interior hole bound")
        used=defaultdict(list)
        outer_partners=set()
        isolated=0
        for z in inner:
            require(z in self.slots, "hole on seam or reachable from a small vertex")
            ti,coords,split=self.slots[z]
            tri=self.triangles[ti]
            if split is None:
                require(ell==2*k and len(self.triangles)==1 and A==self.vertices_a, "isolated tile escape")
                for j in range(3):
                    partner=subtract(z, scale(tri,k)[j])
                    require(partner in self.q and not self.q[partner] and partner not in B,
                            "isolated center misses all three edge midpoints")
                isolated+=1
                stats["isolated unimodular" if k==self.vol==1 else "isolated other"]+=1
                continue
            al,bl,mode=split
            a,b=cart(tri,al),cart(tri,bl)
            require(a in self.p and a not in A and b in self.inner_b and b in B,
                    "physical assignment")
            used[a].append(ti)
            stats[mode]+=1
            if not self.p[a]:
                require(mode=="integral" and al.count(0)==1,"outer site must be on a single edge")
                zero=al.index(0)
                j=(zero+1)%3
                partner=subtract(z,scale(tri,k)[j])
                require(partner in self.q and not self.q[partner] and partner not in B,
                        "missing boundary partner")
                bc=bary(tri,partner,ell)
                require(bc[j]==0 and all(c>0 for i,c in enumerate(bc) if i!=j),
                        "boundary partner at vertex")
                require(partner not in outer_partners, "boundary partner reused")
                outer_partners.add(partner)
                stats["paired outer sites"]+=1
        for a,tiles in used.items():
            require(len(tiles)==len(set(tiles)), "noninjective local charge")
            require(len(tiles)<=1+self.p[a], "global charge multiplicity")
            if len(tiles)==2:
                stats["double seam charges"]+=1
        if not isolated:
            require(k*ell*out_def<=(k+ell)*(ell*a_def+k*b_def),"combined deficit allowance")
        else:
            require(isolated==1 and len(inner)==1,"several isolated centers")
        ta,tb,tc=self.tau(A,self.p),self.tau(B,self.q),self.tau(sums,self.r)
        surplus=tc-ta-tb
        require(surplus>=0 and surplus*surplus>=4*ta*tb,"source triangulation inequality")
        stats["tested supports"]+=1
        stats["true interior holes"]+=len(inner)
        stats["true boundary holes"]+=len(exterior)
        return used, inner


def local_seam_control(stats):
    # In the unit square the assignable sites in the two open fan triangles
    # map to the same interior point of 2P. A global corner can fill these
    # sites. This control tests the multiplicity allowance before filling.
    square=Geometry(((0,0),(1,0),(1,1),(0,1)),2,3)
    charge_sites=[]
    for z in ((3,2),(2,3)):
        ti,coords,split=square.slots[z]
        a,b,mode=split
        require(mode=="integral", "seam control not integral")
        charge_sites.append((ti,cart(square.triangles[ti],a)))
    require(charge_sites==[(0,(1,1)),(1,(1,1))], "two local charges on common seam")
    stats["double-seam local control"]=1


def subsets(sites):
    ordered=sorted(sites)
    for mask in range(1<<len(ordered)):
        yield {v for i,v in enumerate(ordered) if (mask>>i)&1}


def supports(geo, rng):
    mandatory_a=geo.vertices_a
    mandatory_b=geo.inner_b|geo.vertices_b
    opt_a=geo.p.keys()-mandatory_a
    opt_b=geo.q.keys()-mandatory_b
    if len(opt_a)+len(opt_b)<=8:
        for a in subsets(opt_a):
            for b in subsets(opt_b):
                yield mandatory_a|a,mandatory_b|b
    else:
        yield mandatory_a,mandatory_b
        yield set(geo.p),set(geo.q)
        yield mandatory_a, set(geo.q)
        yield set(geo.p),mandatory_b
        qa=sorted(opt_a)
        qb=sorted(opt_b)
        for da,db in ((9,9),(8,4),(4,8),(2,2),(1,2),(2,1),(8,8),(3,5)):
            yield (mandatory_a|{v for v in qa if rng.randrange(da)==0},
                   mandatory_b|{v for v in qb if rng.randrange(db)==0})


def main():
    rng=Random(476301)
    stats=Counter()
    local_seam_control(stats)
    # This skew quadrilateral realizes both charges as actual missing sums.
    skew=Geometry(((0,0),(0,-3),(3,0),(6,4)),3,4)
    used,inner=skew.check(skew.vertices_a,skew.vertices_b|skew.inner_b,stats)
    require(set(used[(3,0)])=={0,1} and {(9,-3),(18,8)}<=inner,
            "both missing sites must charge the common small diagonal at (3,0)")
    for z in ((9,-3),(18,8)):
        tile,_,(a,_,_)=skew.slots[z]
        require(cart(skew.triangles[tile],a)==(3,0),"different physical double charge")
    stats["polygons and scale pairs"]+=1
    stats["true interior holes with g=1"]+=len(inner)
    polygons=(
        ((0,0),(1,0),(0,1)),
        ((0,0),(2,0),(0,1)),
        ((0,0),(3,0),(0,3)),
        ((-2,-1),(1,-1),(2,2)),
        ((0,0),(1,0),(1,1),(0,1)),
        ((0,0),(2,0),(3,1),(0,2)),
        ((-2,0),(-1,-2),(1,-1),(2,1),(0,2)),
        ((0,0),(2,-1),(4,0),(3,2),(1,3),(-1,2)),
    )
    for poly in polygons:
        for k,ell in ((1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7)):
            geo=Geometry(poly,k,ell)
            stats["polygons and scale pairs"]+=1
            for A,B in supports(geo,rng):
                _, inner=geo.check(A,B,stats)
                if ell==k+1:
                    stats["true interior holes with g=1"]+=len(inner)
    for label in ("integral","fractional e=1","fractional e=2","paired outer sites",
                  "isolated unimodular","isolated other","true interior holes with g=1",
                  "true boundary holes","double-seam local control","double seam charges"):
        require(stats[label]>0, "missing coverage: "+label)
    for label in sorted(stats):
        print(f"{label}: {stats[label]}")


if __name__=="__main__":
    main()
