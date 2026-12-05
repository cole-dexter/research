"""Exact scalar checks for the jointly compressed cyclic index-seven triangle."""
from itertools import accumulate, product

T = (0,1,2,4,7)
R = (1,2,4)
def local_growth(u, heights):
    return len({x+y for x in u for y in heights}) - len(u)

def bounded_gaps(m, width):
    for gaps in product(range(1,width+1), repeat=m-1):
        yield (0,*accumulate(gaps))

def k(u):
    return (0,4,6,6)[u] if u < 4 else 7

def ell(u):
    return 2 if u == 1 else 3

def joint_cost(u):
    return min(k(x)+max(k(y),x+ell(x)-y)
               for x in range((u+1)//2,u+1) for y in (u-x,))

def target(G):
    return 2*28+(G-7)**2

def budgets(limit):
    f = [0]
    for G in range(1,limit+1):
        options = [f[-1]]
        for u in range(1,G):
            remaining = G-joint_cost(u)
            if remaining >= u:
                options.append(u + f[remaining])
        f.append(max(options))
    return f

if __name__=='__main__':
    mins = [min(local_growth(u,T) for u in bounded_gaps(m,7)) for m in range(1,5)]
    assert mins == [4,6,6,7]
    assert len({b-a for i,a in enumerate(R) for b in R[i+1:]}) == 3
    costs=[joint_cost(u) for u in range(1,30)]
    assert costs == [7,8,10,11,12,12,13,13,13]+[14]*20
    f=budgets(80)
    assert all(28*n <= target(G) for G,n in enumerate(f))
    print('Single-layer T minima',mins)
    print('Joint costs u=1..10', costs[:10])
    print('Exact f(0..39)', f[:40])
    print('Budget inequalities checked through 80; induction starts at 40.')
