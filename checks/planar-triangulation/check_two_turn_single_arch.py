"""Reproducible verification for two-turn single-arch profiles and N = 7, 8 rank certificates.

From the repository root:
    python3 -I checks/planar-triangulation/check_two_turn_single_arch.py
Only Python's standard library is required.
"""

from functools import lru_cache
import gzip
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path
from random import Random


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int


def comparison(first, second):
    return tuple(a - b for a, b in zip(first, second)), 0


def verify_certificate_length(n, data):
    """Exact integer Farkas certificate replay for both staircases at length N."""
    dim = 2 * n - 1
    zero = (0,) * dim
    basis = [tuple(int(i == j) for j in range(dim)) for i in range(dim)]
    a = [zero, *basis[:n - 1], zero]
    b = [zero, *basis[n - 1:]]
    inputs = [(v, 1) for v in basis[:-1]] + [(basis[-1], 0)]
    cells = [{i: tuple(x + y for x, y in zip(a[i], b[k - i]))
              for i in range(max(0, k - n), min(n, k) + 1)}
             for k in range(2 * n)]
    require(len(data) == 2, "missing staircase")
    leaves = splits = 0

    def visit(tree, rows, budget, side):
        nonlocal leaves, splits
        if "dual" in tree:
            coefficients = [0] * dim
            rhs = 0
            for index, scale in tree["dual"]:
                require(integer(index) and 0 <= index < len(rows), "invalid row")
                require(integer(scale) and scale > 0, "invalid multiplier")
                vector, bound = rows[index]
                for j, value in enumerate(vector):
                    coefficients[j] += scale * value
                rhs += scale * bound
            require(not any(coefficients) and rhs > 0, "invalid linear contradiction")
            leaves += 1
            return

        k, indices = tree["chain"]
        require(integer(k) and 1 <= k < 2 * n, "invalid level")
        center = (k + side) // 2
        require(len(indices) == budget[k] + 1, "chain does not exceed budget")
        require(len(set(indices)) == len(indices), "duplicate cell in chain")
        require(all(integer(i) and i in cells[k] and i != center for i in indices),
                "invalid comparison cell")
        chain = [cells[k][i] for i in [*indices, center]]
        children = tree["children"]
        require(len(children) == len(chain) - 1, "missing comparison branch")
        splits += 1
        for first, second, child in zip(chain, chain[1:], children):
            visit(child, rows + [comparison(first, second)], budget, side)

    count = comb(3 * n - 5, n - 3)
    for side, trees in enumerate(data):
        require(len(trees) == count, "missing budget")
        for tree, extras in zip(trees, combinations_with_replacement(range(1, 2 * n), n - 3)):
            budget = [0] * (2 * n)
            for k in (n, *extras):
                budget[k] += 1
            rows = list(inputs)
            for k in range(1, 2 * n):
                if budget[k] == 0:
                    center = (k + side) // 2
                    for i, value in cells[k].items():
                        if i != center:
                            rows.append(comparison(value, cells[k][center]))
            visit(tree, rows, budget, side)
    return 2 * count, leaves, splits


def is_single_arch(seq):
    n = len(seq) - 1
    return all(n * seq[i] > (n - i) * seq[0] + i * seq[n] for i in range(1, n))


def turn_count_and_first_sign(phi):
    last_sign = 0
    first_sign = 0
    turns = 0
    for i in range(len(phi) - 1):
        d = phi[i + 1] - phi[i]
        s = 1 if d > 0 else (-1 if d < 0 else 0)
        if s != 0:
            if first_sign == 0:
                first_sign = s
            if last_sign != 0 and s != last_sign:
                turns += 1
            last_sign = s
    return turns, first_sign


def pinned_ears(seq, pinned_indices):
    pts = [(i, seq[i]) for i in range(len(seq))]
    chords = []
    while len(pts) > 2:
        chosen = -1
        fallback = -1
        for idx in range(1, len(pts) - 1):
            x0, y0 = pts[idx - 1]
            x1, y1 = pts[idx]
            x2, y2 = pts[idx + 1]
            if (x2 - x0) * y1 > (x2 - x0) * y0 + (x1 - x0) * (y2 - y0):
                if x1 in pinned_indices:
                    if fallback == -1:
                        fallback = idx
                else:
                    chosen = idx
                    break
        if chosen == -1:
            chosen = fallback
        chords.append((pts[chosen - 1][0], pts[chosen + 1][0]))
        pts.pop(chosen)
    return chords


def highest_lift_ears(seq):
    n = len(seq) - 1
    pts = [(i, seq[i]) for i in range(n + 1)]
    chords = []
    while len(pts) > 2:
        chosen = -1
        best_lift = None
        for idx in range(1, len(pts) - 1):
            x0, y0 = pts[idx - 1]
            x1, y1 = pts[idx]
            x2, y2 = pts[idx + 1]
            if (x2 - x0) * y1 > (x2 - x0) * y0 + (x1 - x0) * (y2 - y0):
                lift = n * y1 - ((n - x1) * seq[0] + x1 * seq[n])
                if chosen == -1 or lift > best_lift:
                    best_lift = lift
                    chosen = idx
        chords.append((pts[chosen - 1][0], pts[chosen + 1][0]))
        pts.pop(chosen)
    return chords


def all_triangulation_chord_sets(seq):
    n = len(seq) - 1

    @lru_cache(None)
    def rec(i, j):
        if j - i <= 1:
            return [()]
        out = []
        for q in range(i + 1, j):
            if (j - i) * seq[q] > (j - i) * seq[i] + (q - i) * (seq[j] - seq[i]):
                for left in rec(i, q):
                    for right in rec(q, j):
                        out.append(tuple(sorted(((i, j),) + left + right)))
        return sorted(set(out))

    return rec(0, n)


def staircase_ranks_from_levels(a, b, level_sets):
    n = len(a) - 1
    l0 = sum(sum(z < a[k // 2] + b[(k + 1) // 2] for z in level_sets[k])
             for k in range(1, 2 * n))
    l1 = sum(sum(z < a[(k + 1) // 2] + b[k // 2] for z in level_sets[k])
             for k in range(1, 2 * n))
    return l0, l1


def chord_capacity(a, b, chords):
    n = len(a) - 1
    V = [set() for _ in range(2 * n)]
    for k in range(1, 2 * n):
        if k % 2 == 1:
            m = k // 2
            V[k].update((a[m + 1] + b[m], a[m] + b[m + 1]))
    for j, i in chords:
        k = j + i
        V[k].update((a[j] + b[i], a[i] + b[j]))
    l0, l1 = staircase_ranks_from_levels(a, b, V)
    return l0 + l1


def exact_staircases_and_phi(a, b):
    n = len(a) - 1
    S = [{a[i] + b[k - i] for i in range(max(0, k - n), min(n, k) + 1)}
         for k in range(2 * n)]
    l0, l1 = staircase_ranks_from_levels(a, b, S)
    return l0, l1, l0 + l1 - 2 * (n - 1)


def verify_counterexamples():
    # 1a. N = 7 equal-slope single-profile ear failure (highest-lift ear deletion).
    a1 = (0, 29, 44, 45, 55, 58, 43, 0)
    b1 = (0, 852, 499, 259, 27, 10, 43, 0)
    phi1 = tuple(y - x for x, y in zip(a1, b1))
    require(is_single_arch(a1) and is_single_arch(b1), "1a arches")
    require(turn_count_and_first_sign(phi1) == (2, 1), "1a two turns")
    cap1 = chord_capacity(a1, b1, highest_lift_ears(a1))
    l0_1, l1_1, true_phi1 = exact_staircases_and_phi(a1, b1)
    require(cap1 == 10 and 2 * (len(a1) - 2) == 12 and true_phi1 == 39,
            f"1a mismatch: cap={cap1}, phi={true_phi1}")
    require(l0_1 >= 6 and l1_1 >= 6, "1a individual staircases")

    # 1b. N = 7 valley-pinned single-profile ear failure with phi_0 == phi_v == 0.
    a2 = (0, 1, 8, 17, 46, 64, 26, 0)
    b2 = (0, 840, 258, 194, 46, 64, 106, 80)
    phi2 = tuple(y - x for x, y in zip(a2, b2))
    require(is_single_arch(a2) and is_single_arch(b2), "1b arches")
    require(turn_count_and_first_sign(phi2) == (2, 1) and phi2[0] == phi2[5] == 0, "1b turns")
    cap2 = chord_capacity(a2, b2, pinned_ears(a2, {5}))
    _, _, true_phi2 = exact_staircases_and_phi(a2, b2)
    require(cap2 == 11 and true_phi2 == 35, f"1b mismatch: cap={cap2}, phi={true_phi2}")

    # 1c. N = 7 uniform failure across ALL legal ear-deletion triangulations of a.
    a3 = (0, 1, 26, 184, 114, 71, 34, 0)
    b3 = (0, 3909, 3934, 2398, 2696, 3287, 3307, 3626)
    phi3 = tuple(y - x for x, y in zip(a3, b3))
    require(is_single_arch(a3) and is_single_arch(b3), "1c arches")
    require(turn_count_and_first_sign(phi3) == (2, 1), "1c two turns")
    tris3 = all_triangulation_chord_sets(a3)
    caps3 = [chord_capacity(a3, b3, chs) for chs in tris3]
    l0_3, l1_3, true_phi3 = exact_staircases_and_phi(a3, b3)
    require(len(tris3) == 3 and caps3 == [8, 8, 8] and true_phi3 == 27,
            f"1c mismatch: caps={caps3}, phi={true_phi3}")
    require((l0_3, l1_3) == (20, 19), f"1c staircases: {(l0_3, l1_3)}")

    # 2. N = 7 sum-profile ear triangulation failure (min_T cap(T_{a+b}) = 11 < 12).
    ah = (0, 112, 45, 8, 231, 53, 736, 0)
    bh = (0, 112, 45, 300, 90, 53, 736, 0)
    phih = tuple(y - x for x, y in zip(ah, bh))
    hh = tuple(x + y for x, y in zip(ah, bh))
    require(is_single_arch(ah) and is_single_arch(bh), "2 arches")
    require(turn_count_and_first_sign(phih) == (2, 1), "2 two turns")
    tris_h = all_triangulation_chord_sets(hh)
    caps_h = sorted(chord_capacity(ah, bh, chs) for chs in tris_h)
    _, _, true_phih = exact_staircases_and_phi(ah, bh)
    require(caps_h == [11, 13, 13, 15] and true_phih == 19,
            f"2 mismatch: caps={caps_h}, phi={true_phih}")

    # 3. N = 10 valley-star augmentation failure E_v(a) U Star(v).
    astar = (0, 1, 17, 33, 167, 135, 763, 24, 14, 7, 0)
    bstar = (0, 1386, 584, 437, 344, 312, 803, 519, 509, 502, 543)
    phistar = tuple(y - x for x, y in zip(astar, bstar))
    require(is_single_arch(astar) and is_single_arch(bstar), "3 arches")
    require(turn_count_and_first_sign(phistar) == (2, 1), "3 two turns")
    star_chords = pinned_ears(astar, {6}) + [(min(x, 6), max(x, 6)) for x in range(11) if x != 6]
    cap_star = chord_capacity(astar, bstar, star_chords)
    _, _, true_phi_star = exact_staircases_and_phi(astar, bstar)
    require(cap_star == 17 and 2 * (len(astar) - 2) == 18 and true_phi_star == 76,
            f"3 mismatch: cap={cap_star}, phi={true_phi_star}")

    # 4. N = 29 simultaneous failure of BOTH E_v(a) and E_p(b) (max(cap_a, cap_b) < 2(N-1)).
    M = 14
    N = 2 * M + 1
    p, v = M, M + 1
    slope = 200
    a29 = [0] * (N + 1)
    a29[M] = 1
    a29[M + 1] = 500000
    for j in range(M + 2, N):
        d = N - j
        a29[j] = d * (d + 1) // 2
    prev_phi = -slope * N
    for i in range(1, M + 1):
        ub = a29[N - i] + slope * (2 * i - N) - prev_phi
        if i < M:
            a29[i] = ub if i <= M // 2 else 1
        prev_phi = a29[N - i] - a29[i] + slope * (2 * i - N)
    b29 = [a29[N - i] + slope * (2 * i - N) for i in range(N + 1)]
    phi29 = [b29[i] - a29[i] for i in range(N + 1)]
    require(is_single_arch(a29) and is_single_arch(b29), "4 arches")
    require(turn_count_and_first_sign(phi29) == (2, 1), "4 two turns")
    ca29 = pinned_ears(a29, {v})
    cb29 = pinned_ears(b29, {p})
    cap_a29 = chord_capacity(a29, b29, ca29)
    cap_b29 = chord_capacity(a29, b29, cb29)
    cap_union29 = chord_capacity(a29, b29, ca29 + cb29)
    _, _, true_phi29 = exact_staircases_and_phi(a29, b29)
    target29 = 2 * (N - 1)
    require(cap_a29 == 54 and cap_b29 == 51 and target29 == 56,
            f"4 simultaneous failure mismatch: {cap_a29}, {cap_b29}")
    require(cap_union29 == 87 and true_phi29 == 735,
            f"4 union/true_phi mismatch: {cap_union29}, {true_phi29}")


def check_two_turn_analytical_bounds(a, b):
    """Verify every constructive claim of the all-length two-turn theorem on (a, b)."""
    n = len(a) - 1
    phi = [b[i] - a[i] for i in range(n + 1)]
    turns, first_sign = turn_count_and_first_sign(phi)
    require(turns == 2, "expected exact two-turn difference")
    if first_sign == -1:
        a, b = b, a
        phi = [-x for x in phi]
    # Locate canonical turning peak p and interior valley v (0 < p < v < n).
    p = 0
    while p + 1 <= n and phi[p + 1] >= phi[p]:
        p += 1
    v = p
    while v + 1 <= n and phi[v + 1] <= phi[v]:
        v += 1
    require(0 < p < v < n, f"invalid turning indices p={p}, v={v}")
    require(all(phi[i] <= phi[i + 1] for i in range(v, n)), "not nondecreasing after v")

    ca = pinned_ears(a, {v})
    cb = pinned_ears(b, {p})

    # Check safe chords of E_v(a):
    dv = 0
    zl = 0
    zma = 0
    assigned_a = [set() for _ in range(2 * n)]
    for u, w in ca:
        k = u + w
        in_dv = (not (u == 0 and w == n)) and (u < v < w) and (phi[u] > phi[v] and phi[w] > phi[v]) and (k > 2 * p)
        if in_dv:
            dv += 1
            continue
        if k <= 2 * p:
            zl += 1
            val = a[w] + b[u]
        else:
            if k < 2 * v:
                zma += 1
            val = min(a[u] + b[w], a[w] + b[u])
        c_minus = min(a[k // 2] + b[(k + 1) // 2], a[(k + 1) // 2] + b[k // 2])
        require(val < c_minus and val not in assigned_a[k],
                f"safe chord ({u},{w}) at k={k} violated strictness or distinctness")
        assigned_a[k].add(val)

    # Check safe chords of E_p(b) symmetrically:
    dp = 0
    zr = 0
    zmb = 0
    assigned_b = [set() for _ in range(2 * n)]
    for u, w in cb:
        k = u + w
        in_dp = (not (u == 0 and w == n)) and (u < p < w) and (phi[u] < phi[p] and phi[w] < phi[p]) and (k < 2 * v)
        if in_dp:
            dp += 1
            continue
        if k >= 2 * v:
            zr += 1
            val = a[w] + b[u]
        else:
            if k > 2 * p:
                zmb += 1
            val = min(a[u] + b[w], a[w] + b[u])
        c_minus = min(a[k // 2] + b[(k + 1) // 2], a[(k + 1) // 2] + b[k // 2])
        require(val < c_minus and val not in assigned_b[k],
                f"safe b-chord ({u},{w}) at k={k} violated strictness or distinctness")
        assigned_b[k].add(val)

    jumps = sum(phi[m] != phi[m + 1] for m in range(n))
    require(jumps >= 3, "two turns require at least 3 jumps")
    _, _, true_phi = exact_staircases_and_phi(a, b)
    bound_obs = jumps - 2 * min(dv, dp)
    bound_zone = 2 * zl + 2 * max(zma, zmb) + 2 * zr + jumps - 2 * (n - 1)
    require(true_phi >= max(bound_obs, bound_zone) and true_phi >= 0,
            f"bound failure: true_phi={true_phi}, obs={bound_obs}, zone={bound_zone}")
    return max(bound_obs, bound_zone) >= 0


def verify_two_turn_families():
    rng = Random(20261203)
    checked = 0
    analytically_covered = 0
    for n in range(3, 18):
        for _ in range(55):
            p = rng.randrange(1, n - 1)
            v = rng.randrange(p + 1, n)
            sign = rng.choice((-1, 1))
            slope_a = rng.choice((-3, 0, 5))
            slope_b = rng.choice((-4, 0, 7))
            # Build single-arch a and two-turn phi with plateaus and ties allowed.
            phi = [rng.randrange(-20, 21)]
            for i in range(n):
                if i < p:
                    step = rng.choice((0, 0, 1, 3, 8))
                elif i < v:
                    step = -rng.choice((0, 0, 1, 4, 9))
                else:
                    step = rng.choice((0, 0, 1, 3, 7))
                phi.append(phi[-1] + sign * step)
            turns, _ = turn_count_and_first_sign(phi)
            if turns != 2:
                continue
            a = [0] * (n + 1)
            b = [0] * (n + 1)
            a[0], a[n] = 0, slope_a * n
            b[0], b[n] = phi[0], slope_a * n + phi[n]
            for i in range(1, n):
                ca_line = ((n - i) * a[0] + i * a[n]) // n
                cb_line = ((n - i) * b[0] + i * b[n]) // n
                lo = max(ca_line, cb_line - phi[i]) + 1
                a[i] = lo + rng.randrange(1, 50) + slope_b * 0
                b[i] = a[i] + phi[i]
            if is_single_arch(a) and is_single_arch(b):
                checked += 1
                if check_two_turn_analytical_bounds(a, b):
                    analytically_covered += 1
    require(checked >= 350, f"expected >= 350 valid pairs, got {checked}")
    return checked, analytically_covered


def main():
    cert_path = Path(__file__).with_name("seven_eight_arch_rank.json.gz")
    with gzip.open(cert_path, "rt", encoding="utf-8") as fh:
        cert_data = json.load(fh)
    b7, l7, s7 = verify_certificate_length(7, cert_data["7"])
    b8, l8, s8 = verify_certificate_length(8, cert_data["8"])
    require((b7, l7, s7) == (3640, 4174, 498), f"unexpected N=7 stats: {(b7, l7, s7)}")
    require((b8, l8, s8) == (23256, 25622, 2179), f"unexpected N=8 stats: {(b8, l8, s8)}")

    verify_counterexamples()
    checked, covered = verify_two_turn_families()

    print(f"N=7 certificate passed: {b7} budgets, {l7} contradictions, {s7} splits.")
    print(f"N=8 certificate passed: {b8} budgets, {l8} contradictions, {s8} splits.")
    print("All 6 valley-crossing counting-rule counterexamples verified (with exact Phi > 0).")
    print(f"Verified {checked} two-turn single-arch pairs across N=3..17 "
          f"({covered} covered directly by the safe-chord/three-zone formulas).")


if __name__ == "__main__":
    main()
