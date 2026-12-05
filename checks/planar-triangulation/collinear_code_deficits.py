"""Exact replay of the collinear-erosion profile and its actual Minkowski sum."""
from collections import defaultdict

from balanced_erosion import columns, data, det, edges, hull, require, shifts, sub


def verify(k, N):
    P = hull([(0, 0), (2*N, 1), (N, N*N + 2)])
    Q = hull([(1, 1), (2*N-1, 2), (2*N-2, 2*N+1-k),
              (N, N*N+2-k), (2, 2*N-k)])
    T, a, n = data(P)
    t, b, m = data(Q)
    require((a, b, T, T-t) == (3, 5, 2*N**3+3*N, (4*k+8)*N-6*k), 'area / boundary')
    E = shifts(P, Q)
    strict = {z for z in E if all(det(edge, sub((x+z[0], y+z[1]), vertex)) > 0
                                  for x, y in Q for vertex, edge in edges(P))}
    require(E == {(0, r) for r in range(k+1)}, 'feasible translations')
    require(strict == {(0, r) for r in range(k)}, 'strict translations')
    F = n+m-3-len(E)
    J = max(n-a-len(strict)+m-2, n-len(E)+m-b-2)
    require((2*F, 2*J) == (T+t+4-2*k, T+t+2-2*k), 'interpolation gains')
    if N == 2*k**3+1:
        require((T+t-2)**2 < 4*T*t, 'arithmetic/geometric mean gap below one')
        require((1+F+J+2*k-6)**2 < 4*T*t, 'combined budget shortage')

    # Construct the actual sum one full integer interval at a time.
    pc, qc = columns(P), columns(Q)
    geom = hull([(x+u, y+v) for x, y in P for u, v in Q])
    target = columns(geom)
    intervals = defaultdict(list)
    for x, (lo, hi) in pc.items():
        for u, (bot, top) in qc.items():
            intervals[x+u].append((lo+bot, hi+top))
    require(intervals.keys() == target.keys(), 'output columns')
    for x, pieces in intervals.items():
        pieces.sort()
        lower, upper = pieces[0]
        for bot, top in pieces[1:]:
            require(bot <= upper+1, 'gap between input sums')
            upper = max(upper, top)
        require((lower, upper) == target[x], 'missing output site')
    W, _, _ = data(geom)
    require(W-T-t == 2*(2*N**3+(1-2*k)*N+1), 'exact mixed area')
    require(W-T-t >= 0 and (W-T-t)**2 >= 4*T*t, 'triangulation inequality')

    # Upper bound every strict support record by counting all incidences
    # of initially violated Q walls at exterior lattice sites.
    R = hull(Q + [(x, y+k) for x, y in Q])
    rc = columns(R)
    wall_normals = [(dy, -dx) for _, (dx, dy) in edges(Q)]
    dot = lambda v, p: v[0]*p[0] + v[1]*p[1]
    supports = [max(dot(v, a) for a in R) for v in wall_normals]
    exterior, records, multi = 0, 0, 0
    for x, (lo, hi) in pc.items():
        shell = [range(lo, hi+1)]
        if x in rc:
            bot, top = rc[x]
            shell = [range(lo, bot), range(top+1, hi+1)]
        for segment in shell:
            for y in segment:
                count = sum(dot(v, (x, y)) > h for v, h in zip(wall_normals, supports))
                exterior += 1
                records += count
                multi += (count > 1)
    require(exterior == 4*N-2*k-1 and multi <= 5 and records <= exterior+20,
            'exposed wall charges')
    return F, J, T*t, W, exterior, records


if __name__ == '__main__':
    cases = [(k, 2*k+b) for k in range(3, 16) for b in (7, 11, 15)]
    cases += [(k, 2*k**3+1) for k in (3, 4, 5)]
    for k, N in cases:
        result = verify(k, N)
    print(f'{len(cases)} exact polygon pairs: two gains, translations, actual sums and shell bounds passed')
    print(f'k={k}, N={N}: F0, J0, Tt, doubled sum area, exterior sites, wall incidences = {result}')
