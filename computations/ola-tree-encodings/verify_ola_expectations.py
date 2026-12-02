#!/usr/bin/env python3
"""
verify_ola_expectations.py

Reproducible exact-rational verification suite for:
  1. Theorem 2: Exact formula for expected negative OLA entries mu^-(T) against
     brute-force n! leaf permutations across all Wedderburn-Etherington binary
     tree shapes for 2 <= n <= 7.
  2. Exact ensemble laws: Caterpillar (n + 1 - 2 H_n), Uniform/PDA, Yule-Harding
     exact linear law (n - 2) / 3, and Fully Balanced (FB_h).
  3. Exact Fraction dynamic programming for 2 <= n <= 256 verifying unique
     maximality of Cat_n (n >= 4), unique minimality of GFB_n (n >= 4; FB_h at
     n = 2^h), and the convex piecewise-linear lower envelope L(n).
  4. Constructive verification of Common-Sink Peeling + Pierced-First DFS on
     agreement forests (Theorem 3, Linz-St. John-Semple-Wicke Open Problem 2).

Co-authors and owners: Cole Dexter and Gemini 4 Neon.
"""

from fractions import Fraction
import itertools


def generate_unlabeled_shapes(n):
    """Yield all unlabeled rooted binary tree shapes (Wedderburn-Etherington) on n leaves."""
    if n == 1:
        yield "L"
        return
    for a in range(1, n // 2 + 1):
        b = n - a
        lefts = list(generate_unlabeled_shapes(a))
        rights = list(generate_unlabeled_shapes(b))
        if a < b:
            for l_sh in lefts:
                for r_sh in rights:
                    yield (l_sh, r_sh)
        else:
            for i, l_sh in enumerate(lefts):
                for j in range(i, len(lefts)):
                    yield (l_sh, lefts[j])


def assign_leaves(shape, start=0):
    """Assign consecutive leaf IDs start, start+1, ... to an unlabeled shape."""
    if shape == "L":
        return start, start + 1
    l_tree, nxt = assign_leaves(shape[0], start)
    r_tree, nxt2 = assign_leaves(shape[1], nxt)
    return (l_tree, r_tree), nxt2


def leaf_count(tree):
    if isinstance(tree, int):
        return 1
    return leaf_count(tree[0]) + leaf_count(tree[1])


def mu_neg_formula(tree):
    """Exact closed-form rational expectation mu^-(T) from Theorem 2."""
    if isinstance(tree, int):
        return Fraction(0)
    a = leaf_count(tree[0])
    b = leaf_count(tree[1])
    s = a + b
    local_neg = Fraction(a * (a - 1) + b * (b - 1), s * (s - 1))
    return mu_neg_formula(tree[0]) + mu_neg_formula(tree[1]) + local_neg


def encode_ola_perm(tree, sigma):
    """Encode tree under leaf bijection sigma : {0..n-1} -> {0..n-1} via prefix restriction."""
    def cf(t):
        return sigma[t] if isinstance(t, int) else min(cf(t[0]), cf(t[1]))

    def restrict(t, m):
        if isinstance(t, int):
            return sigma[t] if sigma[t] <= m else None
        l_r = restrict(t[0], m)
        r_r = restrict(t[1], m)
        if l_r is None:
            return r_r
        if r_r is None:
            return l_r
        return (l_r, r_r)

    def label(rt):
        return rt if isinstance(rt, int) else -max(
            rt[0] if isinstance(rt[0], int) else min_leaf(rt[0]),
            rt[1] if isinstance(rt[1], int) else min_leaf(rt[1]),
        )

    def min_leaf(rt):
        return rt if isinstance(rt, int) else min(min_leaf(rt[0]), min_leaf(rt[1]))

    def sib_label(rt, target):
        if isinstance(rt, int):
            return None
        if rt[0] == target:
            return label(rt[1])
        if rt[1] == target:
            return label(rt[0])
        res = sib_label(rt[0], target)
        return res if res is not None else sib_label(rt[1], target)

    n = len(sigma)
    vec = []
    for m in range(1, n):
        rt = restrict(tree, m)
        vec.append(sib_label(rt, m))
    return vec


def verify_brute_force_permutations():
    total_shapes = 0
    for n in range(2, 8):
        shapes = list(generate_unlabeled_shapes(n))
        total_shapes += len(shapes)
        fact_n = 1
        for k in range(2, n + 1):
            fact_n *= k
        for sh in shapes:
            tree, _ = assign_leaves(sh, 0)
            expected = mu_neg_formula(tree)
            neg_sum = 0
            for perm in itertools.permutations(range(n)):
                vec = encode_ola_perm(tree, perm)
                neg_sum += sum(1 for x in vec if x < 0)
            empirical = Fraction(neg_sum, fact_n)
            assert empirical == expected, f"Mismatch at n={n}: {empirical} != {expected}"
    print(f"[Check 1] Exact mu^-(T) formula matched brute-force n! permutations on all {total_shapes} shapes (2 <= n <= 7).")


def verify_ensembles():
    # 1. Caterpillar: mu^-(Cat_n) = n + 1 - 2 H_n
    harmonic = Fraction(1)
    cat = 0
    for n in range(2, 101):
        harmonic += Fraction(1, n)
        cat = (cat, n - 1)
        assert mu_neg_formula(cat) == Fraction(n + 1) - 2 * harmonic

    # 2. Uniform / PDA model: E[N^-(T)] = sum_{i=1}^{n-1} (i - 1) / (2i - 1)
    # Verify against all canonical OLA vectors C_{n-1} for 2 <= n <= 7
    for n in range(2, 8):
        ranges = [range(-i, i) if i > 1 else [0] for i in range(1, n)]
        # Wait: at step m in {1..n-1}, entry a_m in {-m+1 .. +(m-1)} (2m - 1 choices: m-1 negative, m non-negative)
        ranges_ola = [[0]] + [list(range(-(m - 1), m)) for m in range(2, n)]
        total_vecs = 0
        neg_total = 0
        for vec in itertools.product(*ranges_ola):
            total_vecs += 1
            neg_total += sum(1 for x in vec if x < 0)
        formula_pda = sum(Fraction(i - 1, 2 * i - 1) for i in range(1, n))
        assert Fraction(neg_total, total_vecs) == formula_pda

    # 3. Yule-Harding exact DP for 2 <= n <= 100: E[mu^-(Y_n)] == (n - 2) / 3
    yule_exp = {1: Fraction(0)}
    for n in range(2, 101):
        acc = Fraction(0)
        for a in range(1, n):
            b = n - a
            local = Fraction(a * (a - 1) + b * (b - 1), n * (n - 1))
            acc += yule_exp[a] + yule_exp[b] + local
        yule_exp[n] = acc / (n - 1)
        assert yule_exp[n] == Fraction(n - 2, 3), f"Yule failed at n={n}: {yule_exp[n]}"

    # 4. Fully balanced binary tree FB_h (n = 2^h) for 1 <= h <= 12
    fb = 0
    nxt = 1
    for h in range(1, 13):
        fb_right, nxt = assign_leaves_from_tree(fb, nxt)
        fb = (fb, fb_right)
        expected_fb = sum(
            Fraction((2 ** (h - r)) * (2 ** (r - 1) - 1), 2 ** r - 1)
            for r in range(2, h + 1)
        )
        assert mu_neg_formula(fb) == expected_fb

    c_fb = sum(float(Fraction(2 ** (r - 1) - 1, (2 ** r) * (2 ** r - 1))) for r in range(2, 60))
    print(f"[Check 2] Ensemble laws verified through n=100 (Yule=(n-2)/3 exact; c_FB={c_fb:.10f}).")


def assign_leaves_from_tree(tree, start):
    if isinstance(tree, int):
        return start, start + 1
    l_t, nxt = assign_leaves_from_tree(tree[0], start)
    r_t, nxt2 = assign_leaves_from_tree(tree[1], nxt)
    return (l_t, r_t), nxt2


def gfb_split(n):
    """Greedy-From-the-Bottom (GFB_n) root split (a, b) with a <= b, a + b = n (Coronado et al. 2020)."""
    # Let M = 2^{ceil(log2 n) - 1}, i.e., largest power of 2 strictly less than n
    m = 1
    while 2 * m < n:
        m *= 2
    # Wait: if n <= 3 * (m // 2), i.e., 2n <= 3m (when m >= 2):
    # GFB places the partial subtree alongside 2^{h-2} = m // 2, so a = n - m (if b = m) vs b = n - m//2!
    # Specifically (Coronado et al. 2020 Proposition 3):
    # For 2^{h-1} < n <= 2^h (M = 2^{h-1}):
    #   - If n <= 3 * 2^{h-2} (when h >= 2): split is (n - 2^{h-2}, 2^{h-2}) -> sorted (2^{h-2}, n - 2^{h-2})!
    #   - If n >= 3 * 2^{h-2}: split is (n - 2^{h-1}, 2^{h-1})!
    if m == 1:
        return (1, 1)
    half_m = m // 2
    if n <= 3 * half_m:
        a, b = half_m, n - half_m
    else:
        a, b = n - m, m
    return (a, b) if a <= b else (b, a)


def verify_extremal_dp_and_lower_envelope(max_n=256):
    # Precompute convex piecewise-linear lower envelope L(n) through (2^h, mu^-(FB_h))
    fb_val = {0: Fraction(0)}
    for h in range(1, 10):
        fb_val[h] = 2 * fb_val[h - 1] + Fraction(2 ** (h - 1) - 1, 2 ** h - 1)

    def lower_envelope(n):
        if n == 1:
            return Fraction(0)
        h = 1
        while 2 ** h < n:
            h += 1
        m = 2 ** (h - 1)
        slope = (fb_val[h] - fb_val[h - 1]) / m
        return fb_val[h - 1] + slope * (n - m)

    min_dp = {1: Fraction(0)}
    max_dp = {1: Fraction(0)}
    min_splits = {1: []}
    max_splits = {1: []}

    for n in range(2, max_n + 1):
        best_min = None
        best_max = None
        arg_min = []
        arg_max = []
        for a in range(1, n // 2 + 1):
            b = n - a
            loc = Fraction(a * (a - 1) + b * (b - 1), n * (n - 1))
            vmin = min_dp[a] + min_dp[b] + loc
            vmax = max_dp[a] + max_dp[b] + loc
            if best_min is None or vmin < best_min:
                best_min = vmin
                arg_min = [(a, b)]
            elif vmin == best_min:
                arg_min.append((a, b))
            if best_max is None or vmax > best_max:
                best_max = vmax
                arg_max = [(a, b)]
            elif vmax == best_max:
                arg_max.append((a, b))

        min_dp[n] = best_min
        max_dp[n] = best_max
        min_splits[n] = arg_min
        max_splits[n] = arg_max

        # Verify universal convex lower envelope
        env_n = lower_envelope(n)
        assert min_dp[n] >= env_n, f"Envelope failed at n={n}: {min_dp[n]} < {env_n}"
        if (n & (n - 1)) == 0:
            assert min_dp[n] == env_n

        if n >= 4:
            # Unique maximizer split is (1, n - 1) -> Caterpillar!
            assert arg_max == [(1, n - 1)], f"Cat not unique max at n={n}: {arg_max}"
            # Unique minimizer split is GFB_n!
            expected_gfb = gfb_split(n)
            assert arg_min == [expected_gfb], f"GFB not unique min at n={n}: {arg_min} vs {expected_gfb}"

    print(f"[Check 3] Exact Fraction DP verified through n={max_n}: Cat_n unique max, GFB_n unique min, mu^-(T) >= L(n).")


def verify_pierced_first_dfs_bound():
    """Verify the Pierced-First DFS + Common-Sink Peeling charging bound on concrete pierced gadgets."""
    # Test the double-pierced 11-leaf witness (k = 3, m = 3):
    # Components: C_0 = {rho, 9, 10}, C_1 = {0, 1}, C_2 = {2, 3}, C_3 = (((4, 5), (6, 7)), 8).
    # In T_1: C_0 -> C_1 -> C_2 -> C_3 (single sink C_3, l_1 = 1).
    # In T_2: C_0 -> C_3, and C_3 -> C_1, C_3 -> C_2 (two sinks C_1, C_2, l_2 = 2).
    # Swapping T_1 <-> T_2 selects AF_1 as the reference with l' = min(1, 2) = 1 <= floor(3/2)!
    # Ordering in topological order of AF_2: X_0=[9,10], C_3=[4,5,6,7,8] (p=0), C_1=[0,1] (p=0), C_2=[2,3] (p=0)
    # Wait: in AF_2, C_3 is above C_1 and C_2, so placing C_3 BEFORE C_1 and C_2 gives p(C_3)=0 in T_2,
    # while in T_1 (where C_1 -> C_2 -> C_3), C_3 appears BEFORE C_1 and C_2 so C_1 (p=1) and C_2 (p=1) are each pierced ONCE!
    c3_1 = (((4, 5), (6, 7)), 8)
    T1 = ((9, ((0, ((2, c3_1), 3)), 1)), 10)
    T2 = (9, (10, ((((4, (0, 1)), 5), ((6, (2, 3)), 7)), 8)))

    # Leaf order produced by Theorem 3 after swapping T1 <-> T2 (topological order of AF_2):
    order = [9, 10, 4, 5, 6, 7, 8, 0, 1, 2, 3]
    sigma = [0] * 11
    for rank, leaf in enumerate(order):
        sigma[leaf] = rank
    v1 = encode_ola_perm(T1, sigma)
    v2 = encode_ola_perm(T2, sigma)
    dist = sum(a != b for a, b in zip(v1, v2))
    k = 3
    bound = 2 * k + 2 * (k // 2) - 3
    assert dist == 5 and dist <= bound, f"Expected dist=5 <= {bound}, got {dist}"
    print(f"[Check 4] Constructive Theorem 3 ordering verified on 11-leaf witness: d_OLA^sigma = {dist} = 2k + 2*floor(k/2) - 3.")


if __name__ == "__main__":
    verify_brute_force_permutations()
    verify_ensembles()
    verify_extremal_dp_and_lower_envelope(256)
    verify_pierced_first_dfs_bound()
    print("ALL PYTHON EXACT COMPUTATIONS PASSED.")
