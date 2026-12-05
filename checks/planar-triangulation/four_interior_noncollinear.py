"""Exact cardinality and filtration checks for four noncollinear interior sites.

Run with python3 -I four_noncollinear.py. The geometric inputs are in the note.
No files, third-party packages, floating point numbers, or search tolerances.
"""

from collections import Counter
from functools import lru_cache


def require(test, message):
    if not test:
        raise ValueError(message)


def profile(t, cap, maximum, *, pencil=False, genus=False):
    """Largest mass obeying the displayed lower charges and the tail budget."""
    def cost(u):
        if pencil:
            # t=9, D>=10; generic-pencil inversion at cost below 10.
            return min(10,4+u) if u!=6 else 9
        ordinary=min(cap,t-5+u)
        if genus and u in (2,3):
            return max(ordinary,t-4+u)
        return ordinary

    threshold=next(u for u in range(1,cap+2) if cost(u)==cap)
    require(all(cost(u)<=cost(u+1) for u in range(1,cap+2)), "cost monotonicity")
    small=[(u,cost(u)) for u in range(1,threshold)]
    Q=[0]*(maximum+1)
    for g in range(1,maximum+1):
        # The empty history and discarded budget are always legal. Among
        # capped candidates the remaining budget is constant, so use g-cap.
        best=Q[g-1]
        if g>=cap+threshold:
            best=max(best,g-cap+Q[g-cap])
        for u,c in small:
            if u+c>g:
                break
            best=max(best,u+Q[g-c])
        Q[g]=best
    return Q,cost


def scan(t, cap, *, pencil=False, genus=False):
    # For large t the note proves masses <=F(g) at g>=3t when cap>=t+1.
    last_y=min(t*t+2,3*t-1) if t>=21 else t*t+2
    Q,cost=profile(t,cap,last_y+t,pencil=pencil,genus=genus)
    rows=[]
    for y in range(t-3,last_y+1):
        for h in range(1,7):
            x=y+t-h
            total=(2*y-h)**2//(4*t)+3
            n_min=total-Q[y]
            e_max=Q[y]+y-n_min
            if (n_min<=Q[x] and 4<=Q[y] and e_max>=3
                    and (e_max-1)**2>=4*n_min):
                rows.append((h,y,x,total))
    return rows,Q,cost


def histories(n,g,Q,cost):
    """Every ordered positive layer-mass tuple that gives exactly n."""
    @lru_cache(None)
    def rec(size,budget):
        if not size:
            return ((),)
        ans=[]
        for u in range(1,min(size,budget)+1):
            remaining=budget-cost(u)
            if remaining<u or size-u>Q[remaining]:
                continue
            ans.extend((u,)+tail for tail in rec(size-u,remaining))
        return tuple(ans)
    return rec(n,g)


def main():
    universal=Counter()
    nonsaturated=Counter()
    for t in range(9,243):
        low=max(t,2*t-20)
        cap=min(2*t-9,low)
        rows,_,_=scan(t,cap)
        if rows:
            universal[t]=len(rows)
        if t>=21:
            require(not rows and cap>=t+1, "large range")
        else:
            rows,_,_=scan(t,10 if t==9 else min(2*t-9,max(t+1,low)),pencil=(t==9))
            if rows:
                nonsaturated[t]=len(rows)
    expected={9:32,10:19,11:10,13:7,14:1,17:31,18:17}
    require(universal==expected, "ordinary-layer survivors")
    require(not nonsaturated, "off-saturation survivors")
    print(f"Ordinary-layer rows by t: {dict(universal)}; D>t: zero")

    final=[]
    for t in sorted(universal):
        if t==9: # paper classifies these primitive-edge triangles as collinear
            continue
        rows,Q,cost=scan(t,t,genus=True)
        for h,y,x,v in rows:
            final.append((t,h,y))
            allowed=[(n,i)
                     for n in range(v-Q[y],Q[x]+1)
                     for i in range(max(4,v-n),min(n-3,Q[y])+1)]
            l=(y-8)//11
            n_ref=4+11*l*(l+1)//2+3*l
            i_ref=1+11*l*(l+1)//2-3*l
            require(allowed==[(n_ref,i_ref)],"input cardinalities")
            expected_i=tuple(11*j-3 for j in range(l,0,-1))+(1,)
            expected_a=tuple(11*j+3 for j in range(l,0,-1))+(4,)
            require(histories(n_ref,x,Q,cost)==(expected_a,), "full-support history")
            require(histories(i_ref,y,Q,cost)==(expected_i,), "strict-interior history")
    require(final==[(11,5,19+11*j) for j in range(10)],"final residual list")
    print("Exactly 10 residual rows: t=11, h=5, y=19+11j for 0<=j<=9")
    print("Each has one cardinality pair and one history each for A and its interior")


if __name__=="__main__":
    main()
