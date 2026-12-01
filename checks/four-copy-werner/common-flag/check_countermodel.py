"""Exact tests for a two-dimensional flag at axial collective charge offset zero.

Python 3.9+ and NumPy required. Run beside countermodel.json. Integer comparisons
certify all conclusions. A square-root estimate is always checked by squaring.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import json
import numpy as np

WORDS = tuple(product(range(3), repeat=3))
LABELS = np.array(list(product(range(3), repeat=6)), dtype=np.int64)
POWERS = 3 ** np.arange(5, -1, -1)
SIZES = (16, -8, 4, -2, 1)


def require(truth, message):
    if not truth:
        raise ValueError(message)


def orbital_data():
    keys, charge_values = [], []
    for uv in LABELS.tolist():
        u, v = uv[:3], uv[3:]
        letters = list(zip(u + [-sum(u)], [(i-sum(v)) % 3 for i in v + [0]]))
        keys.append(min(tuple(sorted(((a+t*b) % 3, sg*b % 3) for a,b in letters))
                        for t in range(3) for sg in (1,2)))
        charge_values.append([SIZES[sum((a+k) % 3 == 0 and b == 0 for a,b in letters)]
                              for k in range(3)])
    key_order = sorted(set(keys))
    require(len(key_order) == 18, 'wrong axial orbit count')
    return np.array([key_order.index(k) for k in keys]), np.array(charge_values).T


def strict_pd(mat):
    """Sylvester test by fraction-free symmetric elimination."""
    a = np.array(mat, dtype=object)
    previous = 1
    require(np.array_equal(a, a.T), 'matrix is not symmetric')
    while len(a):
        pivot = a[0, 0]
        require(pivot > 0, 'nonpositive principal pivot')
        b = pivot*a[1:, 1:] - np.outer(a[1:, 0], a[0, 1:])
        require(not np.any(b % previous), 'inexact Bareiss division')
        a = b // previous
        previous = pivot


def full_partial_transpose(p, r, s):
    w = np.array(WORDS)
    add = ((w[:, None] + w[None, :]) % 3) @ np.array([9, 3, 1])
    sub = ((w[:, None] - w[None, :]) % 3) @ np.array([9, 3, 1])
    phases = (w @ w.T) % 3
    # Reflection v -> -v cancels imaginary parts in each of p,r,s.
    minus = (-w % 3) @ np.array([9, 3, 1])
    mats = []
    for a in (p, r, s):
        a = a.reshape(27, 27)
        require(np.array_equal(a, a[:, minus]), 'imaginary PT remainder')
        mats.append((a @ np.where(phases == 0, 2, -1))[add, sub])
    P, R, S = mats
    strict_pd(np.block([[P+R, 3*S], [3*S, 3*(P-R)]]))


def syndrome_tables(orb):
    """One representative logical frame per isotropic stabilizer plane.

    A new symplectic basis of the one-qutrit quotient permutes chi directions,
    preserved by the tests below. All nine affine syndromes are included.
    """
    u, v = LABELS[:, :3], LABELS[:, 3:]
    symp = (u @ v.T - v @ u.T) % 3
    opposite = ((-LABELS) % 3) @ POWERS
    reps = np.flatnonzero(np.arange(729) < opposite)
    reps_set = set(reps.tolist())
    tables = set()
    frames = 0
    for i in reps:
        for j in reps[(reps > i) & (symp[i, reps] == 0)]:
            plane = {int(((x*LABELS[i]+y*LABELS[j]) % 3) @ POWERS)
                     for x,y in product(range(3), repeat=2)}
            if sorted(plane & reps_set)[:2] != [i,j]:
                continue
            per = reps[(symp[i, reps] == 0) & (symp[j, reps] == 0)]
            a = next(a for a in per if a not in plane)
            b = next(b for b in per if symp[a,b])
            if symp[a,b] == 2:
                b = opposite[b]
            labels = 27*symp[i]+9*symp[j]+3*symp[a]+symp[b]
            cnt = np.bincount(18*labels+orb, minlength=18*81).reshape(9,9,18)
            tables.update(row.astype(np.int8).tobytes() for row in cnt)
            frames += 1
    require(frames == 3640 and len(tables) == 10883, 'incomplete frame catalogue')
    return np.stack([np.frombuffer(t, dtype=np.int8).reshape(9,18) for t in tables])


def flag_polygon():
    # Each halfspace a*x+b*y <= 1 supports x^2+y^2/3 <= 1.
    t_values = [F(0), F(1,6), F(1,3), F(4,7), F(1), F(2)]
    norms = [((1-3*t*t)/(1+3*t*t), 2*t/(1+3*t*t)) for t in t_values]
    norms += [(-a,-b) for a,b in norms]
    vertices = []
    for (a,b),(c,d) in zip(norms, norms[1:]+norms[:1]):
        require(a*a+3*b*b == 1 and a*d > b*c, 'invalid supporting normals')
        den = a*d-b*c
        x,y = (d-b)/den, (a-c)/den
        require(all(g*x+h*y <= 1 for g,h in norms), 'incorrect flag polygon')
        z = lcm(x.denominator, y.denominator)
        vertices.append((z,int(z*x),int(z*y)))
    return vertices


def fourier_norm_squares(rows, words):
    """Return exact squared moduli of unnormalized F_3 Fourier coefficients."""
    phases = (words @ words.T) % 3
    a,b,c = [rows @ (phases == i).astype(np.int64) for i in range(3)]
    require(max(np.max(abs(x)) for x in (a,b,c)) < 10**8,
            'Fourier coordinate exceeds safe int64 bound')
    return a*a+b*b+c*c-a*b-b*c-c*a


def root_upper(nums, scale):
    # The assertion converts the approximate starting point to an integer certificate.
    limit = int(np.max(nums))*scale*scale
    require(limit < 2**62 and np.min(nums) >= 0, 'square root overflows int64')
    scaled = nums * scale**2
    upper = np.ceil(np.sqrt(scaled)).astype(np.int64)
    upper += (upper*upper < scaled)
    require(np.all(upper*upper >= scaled), 'square-root certification failed')
    return upper


def conditional_choi(rows, small_words):
    # A u^2 + B u + C for the cyclic Weyl Choi family, u >= 0.
    for axis in ((0,1),(1,0),(1,1),(1,2)):
        lines = (small_words @ axis) % 3
        for j, line in enumerate(lines):
            e = rows[:,j]
            sums = [rows[:,lines == (line+i) % 3].sum(1) for i in range(3)]
            A = 2*sums[0]+sums[1]-3*e
            B = 3*(e-sums[0])
            C = 2*sums[0]+sums[2]-3*e
            require(max(abs(A).max(),abs(B).max(),abs(C).max()) < 10**8,
                    'quadratic discriminant overflow')
            require(np.all((A >= 0) & (C >= 0) & ((B >= 0) | (4*A*C >= B*B))),
                    'negative conditional cyclic Choi polynomial')


def conditional(v, orb, tables, small_words):
    require(np.all(v >= 0), 'negative conditional Bell weight')
    rows = tables @ v
    conditional_choi(rows, small_words)
    # In dimension three each nonzero Fourier coefficient occurs with its conjugate.
    z = fourier_norm_squares(rows, small_words)
    four = [1,3,4,5]
    require(np.all(root_upper(z[:,four], 1).sum(1) <= rows.sum(1)),
            'conditional projected CCNR failed')
    ambient = fourier_norm_squares(v[orb], LABELS)
    require(root_upper(ambient,1).sum() <= 27*v[orb].sum(), 'conditional 27D CCNR failed')


def flag_ccnr(p,r,s, words):
    # In a bipartite Bell state with a Bob flag, the operator Schmidt singular
    # values are the Frobenius norms of the flag Fourier matrices divided by d.
    ds = len(words)
    dim = 27 if ds == 729 else 3
    require(dim*dim == ds, 'incorrect Bell dimension')
    norm = (fourier_norm_squares(p,words)+fourier_norm_squares(r,words)
            +3*fourier_norm_squares(s,words))
    # Fourier flag matrix squared norm is norm/2. Use 2*norm to avoid radicals.
    require(np.all(root_upper(2*norm,1).sum(-1) <= 2*dim*p.sum(-1)),
            'joint flagged realignment norm exceeds one')


def main():
    data = json.loads(Path(__file__).with_name('countermodel.json').read_text())
    require(all(type(x) is int and abs(x) <= 1000 for row in data for x in row),
            'expected small signed integer coefficients')
    vals = np.array(data, dtype=np.int64)
    require(vals.shape == (3,18), 'incorrect table dimensions')
    orb, h = orbital_data()
    p,r,s = vals[:,orb]
    require(np.all((p>0) & (p*p>r*r+3*s*s)), 'flag block not positive definite')
    trace = int(p.sum())
    h0,h1,h2 = h  # sixteen times actual Werner Bell weights
    num = (2*(h0+h1+h2) @ p + (2*h0-h1-h2) @ r + 3*(h1-h2) @ s)
    score = F(int(num), 96*trace)
    require(trace == 100044 and score == F(-3159,88928), 'incorrect trace or score')
    full_partial_transpose(p,r,s)
    print(f'Normalized score {score}, 729 positive 2x2 flags, full joint PPT strictly positive.')
    tables = syndrome_tables(orb)
    small = np.array(list(product(range(3),repeat=2)))
    for z,x,y in flag_polygon():
        conditional(np.array([z,x,y]) @ vals, orb, tables, small)
    flag_ccnr(p,r,s,LABELS)
    flag_ccnr(*(tables @ v for v in vals), small)
    print('All 12 outer flag-polygon vertices pass cyclic Choi and CCNR on 10883 syndrome tables.')
    print('Unfiltered conditional CCNR, joint flagged CCNR and every projected joint CCNR pass.')


if __name__ == '__main__':
    main()
