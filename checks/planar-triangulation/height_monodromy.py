"""Specialized polynomial remainders and actual sumsets for the height example."""
from pathlib import Path
from runpy import run_path

tau = run_path(str(Path(__file__).with_name('height_multiplicity.py')))['tau']


def modular_rank(rows, prime):
    rows = [list(row) for row in rows]
    pivots = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(pivots,len(rows)) if rows[i][j]%prime),None)
        if i is None:
            continue
        rows[i],rows[pivots] = rows[pivots],rows[i]
        leading = rows[pivots]
        inverse = pow(leading[j],-1,prime)
        for i in range(pivots+1,len(rows)):
            factor = rows[i][j]*inverse
            rows[i] = [(a-factor*b)%prime for a,b in zip(rows[i],leading)]
        pivots += 1
    return pivots


def example(n):
    heights=[0,24*n,24*n+1,48*n+1]
    # Remainders modulo Y^5+7Y^3+3Y+2, in the prime field.
    prime=1009
    remainders = []
    coeff = [1,0,0,0,0]
    for j in range(heights[-1]+1):
        if j in heights:
            remainders.append(coeff)
        carry = coeff[-1]
        coeff = [(a-carry*b)%prime for a,b in zip([0]+coeff[:-1],[2,3,0,7,0])]
    assert modular_rank(remainders,prime)==4
    widths=[3*n,4*n,4*n,12*n]
    a={(x,y) for y,w in zip(heights,widths) for x in range(-w,w+1)}
    b={(x,y) for y,w in zip([0,1,3,5],[n,n-1,n-1,n]) for x in range(-w,w+1)}
    total=tau({(x+u,y+v) for x,y in a for u,v in b})
    t,s=tau(a),tau(b)
    gap=total-t-s
    assert gap>=0 and gap*gap>=4*t*s
    return t,s,total


if __name__=="__main__":
    for n in (2,3,5,8):
        print(n,example(n))
