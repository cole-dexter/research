"""Compare all PPT rays with a literal partial transpose in Z[omega].

Run python3 check_complex_off_axis.py from any directory.
"""
import json
from itertools import product
from pathlib import Path


def mul(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c-b*d


def conj(z):
    a,b = z
    return a-b,-b


def verify(directory):
    from verify_off_axis import LABELS, WORDS, ppt_value, require
    cert = json.loads((directory/'off_axis_polygon.json').read_text())
    roots = [(1,0),(0,1),(-1,-1)]
    # Bell vector b_uv has amplitude omega^(v.s)/sqrt(27) at (s+u,s).
    # Store its UNnormalized bra/ket amplitudes at each physical pair.
    belldata = {}
    for u,v in product(WORDS,repeat=2):
        terms = {}
        for s in WORDS:
            loc = tuple((a+b)%3 for a,b in zip(u,s)),s
            terms[loc] = roots[sum(a*b for a,b in zip(v,s))%3]
        belldata[u+v] = terms
    # Partial transpose takes |x,-x><y,-y| to |x,-y><y,-x|.
    # Evaluate using Bell amplitudes, group the contributions
    # connected by each physical matrix entry, then compare all 729 results.
    entries = []
    for i,x in enumerate(WORDS):
        mx = tuple(-a%3 for a in x)
        for j,y in enumerate(WORDS):
            my = tuple(-a%3 for a in y)
            for label,terms in belldata.items():
                ket,bra = terms.get((y,mx)),terms.get((x,my))
                if ket and bra:
                    entries.append((i,j,label,mul(conj(bra),ket)))
    vectors = {(tuple(r[1]),tuple(r[2])) for vertex in cert["vertices"]
               for _,r in vertex["rays"] if r[0]=='ppt-complex'}
    for real,imag in vectors:
        r = [(a+b,2*b) for a,b in zip(real,imag)]   # a+i sqrt(3)b = (a+b)+2b omega
        rr = [[mul(x,conj(y)) for y in r] for x in r]
        out = {s:[0,0] for s in LABELS}
        for i,j,s,phase in entries:
            a,b = mul(rr[i][j],phase)
            out[s][0] += a
            out[s][1] += b
        for s,(a,b) in out.items():
            require(b == 0 and 2*a == ppt_value(s,real,imag), "literal PT mismatch")
    print(len(vectors),"distinct PPT rays,", len(vectors)*729,"literal Bell expectations agree")


if __name__ == "__main__":
    verify(Path(__file__).parent)
