"""Two-generator metabelian Burnside orders via integral Cayley flows.

Python 3.10+, standard library. Add --test for a second small-case
computation via all power relations and Hermite normal form (SymPy).
"""
from collections import Counter
import sys
from math import prod

def cayley(n):
    """q=x+ny is a vertex. Edges 2q, 2q+1 add (1,0), (0,1)."""
    assert n >= 1
    nodes = range(n*n)
    def plus(x, y):
        return (x % n + y % n) % n + n * ((x // n + y // n) % n)
    def target(i):
        return plus(i//2, (n if i%2 else 1) % (n*n))
    def orbit(q):
        v, out = 0, []
        while True:
            out.append(v)
            v = plus(v,q)
            if v == 0: return frozenset(out)
    def tree(rep):
        # Directed BFS paths from the identity coset in H\Gamma.
        queue, paths, used = [0], {0:[]}, set()
        for v in queue:
            for i in [2*v,2*v+1]:
                t=rep[target(i)]
                if t in paths: continue
                queue.append(t)
                paths[t]=paths[v]+[i]
                used.add(i)
        chords=[i for v in queue for i in (2*v,2*v+1) if i not in used]
        return paths,chords
    return nodes, plus, target, orbit, tree

def transfer(n):
    r"""Orbit sums of fundamental cycles of H\Gamma for cyclic H."""
    nodes,plus,target,orbit,tree=cayley(n)
    idx={e:i for i,e in enumerate(tree(nodes)[1])}
    assert len(idx)==n*n+1
    seen=set()
    for q in nodes:
        H=orbit(q)
        if H in seen or len(H)==1: continue
        seen.add(H)
        rep={}
        for x in nodes:
            if x in rep: continue
            for h in H:rep[plus(x,h)]=x
        paths,chords=tree(rep)
        assert len(paths)*len(H)==n*n
        for i in chords:
            cycle=Counter(paths[i//2]+[i])
            cycle.subtract(paths[rep[target(i)]])
            vec=Counter()
            for e,z in cycle.items():
                for h in H:
                    j=2*plus(e//2,h)+e%2
                    if j in idx: vec[idx[j]]+=z*(n//len(H))
            yield {j:v%n for j,v in vec.items() if v%n}

def power_columns(n):
    """Direct word formula, using a different spanning tree."""
    nodes,plus,target,orbit,_=cayley(n)
    paths=[[2*a for a in range(q%n)]+[2*(q%n+n*b)+1 for b in range(q//n)] for q in nodes]
    tree={e for path in paths for e in path}
    chords=[i for i in range(2*n*n) if i not in tree]
    assert len(chords)==n*n+1
    cycles=[]
    for i in chords:
        c=Counter(paths[i//2]+[i])
        c.subtract(paths[target(i)])
        cycles.append(c)
    for q in nodes:
        for w in [Counter(paths[q])]+cycles:
            flow=Counter()
            v=0
            for _ in range(n):
                for i,z in w.items():
                    flow[2*plus(i//2,v)+i%2]+=z
                v=plus(v,q)
            assert v==0
            yield [flow[i] for i in chords]

def prime_powers(n):
    p=2
    while n>1:
        if n%p==0:
            b=1
            while n%p==0:
                b*=p
                n//=p
            yield p,b
        p+=1

def smith(rows,r,p,b):
    """Quotient of (Z/b)^r by rows, b a power of p.
    Each stage removes unit pivots. The remaining matrix is divisible by p.
    The output counts cyclic factors of order at least p^i for i=1,...,v_p(b).
    """
    counts=[]
    while b>1:
        basis={}
        remaining=[]
        for raw in rows:
            row={j:z%b for j,z in raw.items() if z%b}
            for j,piv in basis.items():
                if j not in row: continue
                t=row.pop(j)
                for i,z in piv.items():
                    new=(row.get(i,0)-z*t)%b
                    if new:row[i]=new
                    else:row.pop(i,None)
            pivot=next((j for j,z in row.items() if z%p),None)
            if pivot is None:
                if row:remaining.append(row)
            else:
                inv=pow(row.pop(pivot),-1,b)
                basis[pivot]={j:z*inv%b for j,z in row.items()}
        rows=[]
        for row in remaining:
            # There can be later pivots in earlier nonunit rows.
            for j,piv in basis.items():
                if j not in row:continue
                t=row.pop(j)
                for i,z in piv.items():row[i]=(row.get(i,0)-z*t)%b
            assert all(z%p==0 for z in row.values())
            rows.append({j:z//p for j,z in row.items() if z})
        r-=len(basis)
        counts.append(r)
        b//=p
    return counts

def compute(n):
    rows=list(transfer(n))
    ranks={p:smith(rows,n*n+1,p,b) for p,b in prime_powers(n)}
    return n*n*prod(p**sum(c) for p,c in ranks.items()),ranks

def hnf_check(n):
    """Independent exact integer elimination for the complete power matrix."""
    from sympy import Matrix,eye
    from sympy.matrices.normalforms import hermite_normal_form
    r=n*n+1
    A=Matrix(list(power_columns(n))).T
    return n*n*abs(hermite_normal_form(A.row_join(n*eye(r)), D=n**r).det())

def test():
    for n in range(1,7):
        assert compute(n)[0]==hnf_check(n)
    for p in (2,3,5,7,11,13):
        assert compute(p)[0]==p**(2+(p-1)*(p-2)//2)
    for n in (1,6,10,14,15):
        predicted=prod(p**(2+(p-1)*(p-2)//2+((n//p)**2-1)*p*(p-1)//2)
                       for p,b in prime_powers(n))
        assert compute(n)[0]==predicted
    for n,e in ((4,10),(8,63),(16,374)):
        assert compute(n)[0]==2**e
    print("Tests passed.",flush=True)

if __name__=='__main__':
    if '--test' in sys.argv:test()
    for n in (list(map(int,[x for x in sys.argv[1:] if x!='--test'])) or list(range(1,10))):
        val,ranks=compute(n)
        print(n,ranks,val,flush=True)
