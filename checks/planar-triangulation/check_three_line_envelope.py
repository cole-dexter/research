"""Exact checks of the three-level envelope theorem and the divisible-row extension."""
from functools import lru_cache
from itertools import product


def require(condition, reference):
    if not condition:
        raise ArithmeticError(reference)


@lru_cache(maxsize=None)
def defects(values):
    # Compare directly against all rational chord ordinates without rounding.
    return tuple(int(any(values[j] * (k-i) > (k-j)*values[i]+(j-i)*values[k]
                         for i in range(j) for k in range(j+1, len(values))))
                    for j in range(len(values)))


@lru_cache(maxsize=None)
def paths(r, s):
    counts = [[0]*(s+1) for _ in range(r+1)]
    for a,b,tie in product(range(s),range(r),range(2)):
        events = [(i*s+a,tie,0) for i in range(r)]
        events += [(j*r+b,1-tie,1) for j in range(s)]
        i = j = 0
        for _,_,kind in sorted(events):
            i += kind == 0
            j += kind == 1
            counts[i][j] += 1
    return counts


def local(a,b):
    r,s = len(a)-1,len(b)-1
    rows = [sorted({a[i]+b[k-i] for i in range(max(0,k-s), min(k,r)+1)})
            for k in range(r+s+1)]
    dc = defects(tuple(row[0] for row in rows))
    da,db = defects(a),defects(b)
    return [[2*rows[i+j].index(a[i]+b[j])+dc[i+j]-da[i]-db[j]
             for j in range(s+1)] for i in range(r+1)]


def example():
    A = {(x,y) for y in range(3) for x in range(8) if y<=2*x<=12+y} - {(3,1)}
    B = {(x,y) for y in range(6) for x in range(8) if 2*y<=5*x<=25+2*y} - {(3,2)}
    C = {(x+z,y+w) for x,y in A for z,w in B}
    def tau(points):
        def boundary(p):
            for q in points - {p}:
                orient = [(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]) for r in points]
                if min(orient)>=0 or max(orient)<=0:
                    return True
            return False
        return 2*len(points) - sum(map(boundary,points)) - 2
    require(tuple(map(len,(A,B,C)))==(19,31,92), "example counts")
    require(tuple(map(tau,(A,B,C)))==(22,48,156), "example triangles")


def main():
    example()
    count = 0
    for s in range(1,7):
        w = paths(2,s)
        for a in product(range(3), repeat=3):
            for b in product(range(3), repeat=s+1):
                g = local(a,b)
                require(all(g[1][j]+g[1][j+1]>=0 for j in range(s)), (a,b,"neighbors"))
                require(sum(w[i][j]*g[i][j] for i in range(3)
                            for j in range(s+1))>=0, (a,b,"total"))
                count += 1
    for s in range(1,65):
        edges = [4*min(j+1,s-j)-int(2*j==s-1) for j in range(s)]
        row = [v+w for v,w in zip([0]+edges, edges+[0])]
        require(row == paths(2,s)[1], ("three-level weights",s))
    for r,q in product(range(2,12),range(1,8)):
        s=q*r
        all_weights=paths(r,s)
        for i in range(1,r):
            counts=[0]*(s+1)
            for J,K,l in product(range(q),range(2),range(q+1)):
                counts[(i-1)*q+J+K+l]+=1
            require([r*r*c for c in counts] == all_weights[i], ("divisible",r,s,i))
    print(f"{count} exact ternary endpoint pairs passed. Explicit weights passed s=1..64.")
    print("All 70 divisible-row schedules passed, 2<=r<=11 and 1<=q<=7.")


if __name__ == "__main__":
    main()
