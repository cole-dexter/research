"""Build and verify a modular Padé certificate from 2d consecutive terms."""
from pathlib import Path
import sys
import numpy as np

P = 65521

def trim(a):
    i = len(a)
    while i and a[i-1] == 0:
        i -= 1
    return a[:i]

def gcd(a, b):
    while len(b):
        rem = a.copy()
        inv = pow(int(b[-1]), -1, P)
        while len(rem) >= len(b):
            coeff = int(rem[-1]) * inv % P
            rem[-len(b):] = (rem[-len(b):] - coeff * b) % P
            rem = trim(rem)
        a, b = b, rem
    return trim(a)

def connection(s):
    # Standard Berlekamp–Massey, used only to find the candidate.
    n = len(s)
    c = np.zeros(n+1, dtype=np.int64)
    b = c.copy()
    c[0] = b[0] = 1
    order, step, last = 0, 1, 1
    for i in range(n):
        disc = int(c[:order+1] @ s[i-order:i+1][::-1]) % P
        if disc:
            saved = c.copy() if 2*order <= i else None
            factor = disc * pow(last, -1, P) % P
            c[step:] = (c[step:] - factor*b[:n+1-step]) % P
            if 2*order <= i:
                order = i+1-order
                b, last, step = saved, disc, 1
                continue
        step += 1
    return trim(c)

def certify(terms, d):
    # Starting at a_1 suffices for eventual as well as full recurrence order.
    s = np.array(terms[1:2*d+1], dtype=np.int64)
    assert len(s) == 2*d
    q = connection(s)
    prod = np.convolve(s,q)[:2*d] % P
    p = trim(prod[:d])
    assert not any(prod[d:]), 'congruence failure'
    g = gcd(q,p)
    print('d:',d,'degQ:',len(q)-1,'degP:',len(p)-1,'degGCD:',len(g)-1,
          'Q[0]:',q[0],'Q[d]:',q[-1])
    assert len(q) == d+1 and q[0] == 1 and len(g) == 1
    return p, q

if __name__ == '__main__':
    terms = [int(x) for x in Path(sys.argv[1]).read_text().splitlines()]
    p, q = certify(terms, int(sys.argv[2]))
    if len(sys.argv) == 4:
        Path(sys.argv[3]).write_text(' '.join(map(str,p))+'\n'+' '.join(map(str,q))+'\n')
