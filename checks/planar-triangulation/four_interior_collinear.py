"""Exact nonsaturated four-collinear-interior case and path weights for saturated case."""
from math import isqrt


def growth_profile(t, last_budget):
    # Nonsaturation gives D >= t+1; Scott also gives D >= 2t-20.
    cap = min(2*t-9, max(t+1, 2*t-20))
    first_capped = cap - (t-5)
    if t == 9:
        cap, first_capped = 10, 7
    short = [(u, min(4+u, 9) if t == 9 else t-5+u)
             for u in range(1, first_capped)]
    values = [0]*(last_budget+1)
    for g in range(t-3, last_budget+1):
        best = g-cap+values[g-cap] if g-cap >= first_capped else 0
        for u, c in short:
            if g-c >= u:
                best = max(best, u+values[g-c])
        values[g] = best
    return values


def nonsaturated():
    budgets = 0
    for t in range(9, 243):
        nmax = 6*(t+1)-1
        ymax = isqrt(2*nmax*t)+3
        Q = growth_profile(t, ymax+t)
        for h in range(1, 7):
            for y in range(t-3, ymax+1):
                budgets += 1
                x = y+t-h
                required = (2*y-h)**2//(4*t)+3
                inside = min(Q[y], nmax-3)
                full = min(Q[x], nmax)
                if inside >= 4 and inside+full >= required and 2*inside+y-required >= 9:
                    raise AssertionError((t,h,y,inside,full,required))
    return budgets


def path_weights(s):
    weights = [0]*(s+1)
    crossings = [0]*s
    for offset in range(s):
        for parity in range(2):
            for tie in range(2):
                events = [(offset, tie, 0), (offset+s, tie, 0)]
                events += [(2*j+parity,1-tie,1) for j in range(s)]
                i = j = 0
                for _,__,step in sorted(events):
                    if step == 0:
                        i += 1
                    else:
                        if i == 1:
                            crossings[j] += 1
                        j += 1
                    if i == 1:
                        weights[j] += 1
    lam = [4*min(j+1,s-j)-(2*j == s-1) for j in range(s)]
    for j in range(s+1):
        if weights[j] != (lam[j-1] if j else 0)+(lam[j] if j<s else 0):
            raise AssertionError((s,j,weights[j],lam))
    for j in range(s):
        expected = 8*min(j,s-1-j)+4-2*(2*j==s-1)
        if crossings[j] != expected or crossings[j] < lam[j]:
            raise AssertionError((s,j,crossings[j],expected,lam[j]))


if __name__ == "__main__":
    print("Nonsaturated budgets excluded:", nonsaturated())
    for s in range(2,65):
        path_weights(s)
    print("Bridge probabilities and adjacent gains verified through s=64.")
