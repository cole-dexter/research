"""Independent integer verification of the finite terminal comparisons.

This checker minimizes cost at fixed mass. It tests the minimum of the
terminal quadratic in the ordinary power basis on the entire unit interval.
Only Python's standard library is required.
"""

from math import isqrt


def root_up(x):
    return 0 if x == 0 else 1 + isqrt(x - 1)


def divide_up(a, b):
    return -(-a // b)


def fixed_mass_costs(s, d, maximum):
    # Write q=u+v, where u is the first positive mass and v is the suffix.
    # The cheapest suffix with mass v, including slack, costs max(u,G(v)).
    # At charge d, the increasing u and decreasing G(q-u) cross only once.
    threshold = d - s + 1
    costs = [0]
    for q in range(1, maximum + 1):
        best = q + d  # the single-mass history is feasible with this budget
        for u in range(1, min(q + 1, threshold)):
            best = min(best, s - 1 + u + max(u, costs[q - u]))
        if q >= threshold:
            low, high = threshold, q
            while low < high:
                middle = (low + high) // 2
                if middle < costs[q - middle]:
                    low = middle + 1
                else:
                    high = middle
            best = min(best, d + low)
            if low > threshold:
                best = min(best, d + costs[q - low + 1])
        assert best >= costs[-1]  # removing a site from a history cannot raise its cost
        costs.append(best)
    # Unoptimized exhaustive recurrence for a prefix of each degree pair.
    for q in range(1, min(maximum, 85) + 1):
        assert costs[q] == min(min(d, s - 1 + u) + max(u, costs[q - u])
                               for u in range(1, q + 1))
    return costs


def twice_gain(cost, s, n, i):
    # Endpoint lower bound after the planar endpoint theorem.
    x = root_up(4 * s * (n + i - 2))
    if i:
        x = max(x, cost[n] + cost[i] - s)
    if n - i >= 4:
        x = max(x, s + n - 2 - 3 * i)
    return x


def positive_on_interval(x, w, s, n, i, t1):
    # Polynomial at f=0 is c, at f=1 is e; middle Bernstein coefficient b.
    c = x*x - 4*s*(n + i - 2)
    e = w*w - 4*s*t1
    b = x*w - 8*s*(i - 1)
    assert min(c, e, x, w) >= 0
    # Power form a*f^2 + 2*l*f + c: test the vertex if it lies inside.
    a, l = c + e - 2*b, b - c
    if a > 0 and 0 < -l < a:
        assert a*c >= l*l, (s, n, i, t1, x, w)


def check_small(s, d):
    bound = 10000
    cost = fixed_mass_costs(s, d, bound + 100)
    endpoints = 0
    for n in range(4, 100):
        for i in range(1, n - 2):
            if 9 * (i - 1) < n - 1:
                # Reconstruct the endpoint directly, without using it as a bound.
                x = cost[n] + cost[i] - s
                if n - i >= 4:
                    x = max(x, s + n - 2 - 3*i)
                assert x >= 0 and x*x >= 4*s*(n+i-2)
                endpoints += 1
    pairs, direct, exceptions = 0, 0, 0
    for i in range(3, bound + 1):
        # Remaining j after the two-sectional-growth large-j bound.
        top = min(i - 3, divide_up((2*s-d)**2 * (i-1), d*d))
        pairs += top + 1
        start = cost[i+3] + cost[i] - s
        target = 8*s*(i-1)
        # Boundary deletion alone covers this initial interval of j en bloc.
        cut = min(i-4, (s+i-2 - divide_up(target, start)) // 3)
        for j in range(max(0, cut+1), top+1):
            direct += 1
            w = twice_gain(cost, s, i, j)
            n = i + 3
            # The endpoint sqrt(4s(n+i-2)) forces x*w>=target at finish.
            finish = max(n, 2 - i + divide_up(target**2, 4*s*w*w))
            while n < finish:
                x = max(w + 2*(s+2), twice_gain(cost, s, n, i))
                if x*w >= target:
                    break  # each certified lower bound for x is nondecreasing in n
                positive_on_interval(x, w, s, n, i, i+j-2)
                exceptions += 1
                n += 1
    degenerate = 0
    for i in range(2, s-1):
        w = 2*(i-1)
        for n in range(i+3, 4*s+2-i):
            x = max(w + 2*(s+2), cost[n] + cost[i] - s, root_up(4*s*(n+i-2)))
            positive_on_interval(x, w, s, n, i, 0)
            degenerate += 1
    return endpoints, pairs, direct, exceptions, degenerate


def check_large():
    triples = 0
    fallback = []
    for s in range(8, 128):
        d = 2*s - 4
        cost = fixed_mass_costs(s, d, 16*s + 5)
        for i in range(s+3, 16*s+1):
            for j in range(min(i-2, divide_up(4*i, (s-2)**2))):
                triples += 1
                w = twice_gain(cost, s, i, j)
                n = i + 3
                x = max(w+2*(s+2), twice_gain(cost, s, n, i))
                while x*w < 8*s*(i-1):
                    fallback.append((s,n,i,j))
                    positive_on_interval(x, w, s, n, i, i+j-2)
                    n += 1
                    x = max(w+2*(s+2), twice_gain(cost, s, n, i))
    return triples, fallback


if __name__ == "__main__":
    degrees = [3, 4, 6, 7, 8, 9]
    rows = [check_small(s, d) for s, d in enumerate(degrees, 2)]
    for s, row in enumerate(rows, 2):
        print("small", s, "endpoint / (i,j) / individual / quadratic / degenerate", *row)
    assert [r[0] for r in rows] == [581]*6
    assert [r[3] for r in rows] == [0, 2, 0, 3, 42, 23013]
    count, last = check_large()
    assert count == 141156 and last == [(8, 16, 13, 0)]
    print("large", count, "triples,", len(last), "quadratic fallback", last)
