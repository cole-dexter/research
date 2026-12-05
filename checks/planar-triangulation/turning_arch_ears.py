"""Exact checks of the turning-arch theorem and the forced midpoint example."""
from functools import lru_cache
from random import Random


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def above(a, i, q, j):
    return (a[q]-a[i])*(j-i) > (a[j]-a[i])*(q-i)


def ears(a,i,j):
    live=list(range(i,j+1))
    chords=[]
    while len(live)>2:
        k=next(k for k in range(1,len(live)-1) if above(a,*live[k-1:k+2]))
        chords.append((live[k-1],live[k+1]))
        del live[k]
    return chords


def levels(a,b):
    n=len(a)-1
    return [{a[i]+b[k-i] for i in range(max(0,k-n),min(n,k)+1)} for k in range(2*n+1)]


def rank(a,b,V):
    n=len(a)-1
    return tuple(sum(sum(z<a[(k+p)//2]+b[(k+1-p)//2] for z in V[k])
                     for k in range(1,2*n)) for p in (0,1))


def check_turn(a,b):
    n=len(a)-1
    def single_peak(f):
        return any(all(x<=y for x,y in zip(f[:q],f[1:q+1]))
                   and all(x>=y for x,y in zip(f[q:],f[q+1:])) for q in range(n+1))
    phi=[v-u for u,v in zip(a,b)]
    if not single_peak(phi):
        a,b=b,a
        phi=[-x for x in phi]
    require(single_peak(phi),"single peak after an optional swap")
    require(all(above(v,0,i,n) for v in (a,b) for i in range(1,n)),"strict input arches")
    chosen=[set() for _ in range(2*n+1)]
    for i,j in ears(a,0,n):
        k=i+j
        x=min(a[i]+b[j],a[j]+b[i])
        centers=[a[(k+p)//2]+b[(k+1-p)//2] for p in (0,1)]
        require(x not in chosen[k] and x<min(centers),"strict and distinct chosen values")
        chosen[k].add(x)
    V=levels(a,b)
    jumps=sum(b[i]-a[i]!=b[i+1]-a[i+1] for i in range(n))
    ranks=rank(a,b,V)
    require(min(ranks)>=n-1 and sum(ranks)>=2*(n-1)+jumps,"full rank gains")


def main():
    rng=Random(683291)
    count=0
    unsplit=0
    for n in range(1,15):
        for q in range(n+1):
            for sign in (-1,1):
                for slope in (-4,0,4):
                    a=[0]+[40+rng.randrange(30) for _ in range(n-1)]+[0]
                    phi=[0]
                    for i in range(n):
                        phi.append(phi[-1]+sign*(1 if i<q else -1)*rng.randrange(3))
                    b=[v+w+slope*i for i,(v,w) in enumerate(zip(a,phi))]
                    a_tilt=[v+slope*i for i,v in enumerate(a)]
                    if all(above(b,0,i,n) for i in range(1,n)):
                        check_turn(a_tilt,b)
                        count+=1
            if n>=3 and 0<q<n:
                a=[0]+[1]*(n-1)+[0]
                a[q]=n+1
                b=[x+min(i*(n-q),q*(n-i)) for i,x in enumerate(a)]
                for v in (a,b):
                    require(any(not above(v,0,i,q) for i in range(1,q)) or
                            any(not above(v,q,i,n) for i in range(q+1,n)),
                            "turn fails to split either profile")
                check_turn(a,b)
                check_turn(b,a)
                unsplit+=2
    a=(0,4,2,2,1,6,0)
    b=(0,7,6,2,6,1,0)
    h=tuple(x+y for x,y in zip(a,b))

    @lru_cache(None)
    def triangulations(i,j):
        if j-i<=1:
            return [()]
        return [((i,j),)+l+r for q in range(i+1,j) if above(h,i,q,j)
                for l in triangulations(i,q) for r in triangulations(q,j)]

    trees=triangulations(0,6)
    V=levels(a,b)
    capacities=[]
    for tree in trees:
        require((3,6) in tree and (0,3) in tree,"forced chords")
        assigned=[{a[k//2]+b[(k+1)//2],a[(k+1)//2]+b[k//2]} for k in range(13)]
        for i,j in tree:
            assigned[i+j].update((a[i]+b[j],a[j]+b[i]))
        capacities.append(sum(rank(a,b,assigned)))
    require(sorted(capacities)==[14,16,16,18],"all triangulation capacities")
    require(V[9]=={2,12} and rank(a,b,V)==(18,15),"full level and staircase ranks")
    print(count,"turning-arch pairs and",unsplit,"unsplit examples; capacities",sorted(capacities),"; ranks",rank(a,b,V))


if __name__=="__main__":
    main()
