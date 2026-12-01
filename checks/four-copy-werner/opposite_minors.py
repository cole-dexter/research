"""Check the fibre multiplicities, the two-plane example and the transverse curvature."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

import parity_zero_neighborhood as prior


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_fibres():
    words = prior.WORDS
    fibres = defaultdict(list)
    for x, y in product(prior.INDICES, repeat=2):
        if prior.distance(x, y) == 2:
            fixed = tuple((i, a, b) for i, (a, b) in enumerate(zip(words[x], words[y])) if a != b)
            fibres[fixed].append((x, y))

    cells = Counter()
    row_pairs = Counter()
    column_pairs = Counter()
    for fibre in fibres.values():
        require(len(fibre) == 3, "unexpected fibre length")
        for (x, y), (u, v) in combinations(fibre, 2):
            cells[x, v] += 1
            cells[u, y] += 1
            row_pairs[tuple(sorted((x, u)))] += 1
            column_pairs[tuple(sorted((y, v)))] += 1

    far = {(x, y): 4 for x, y in permutations(prior.INDICES, 2) if prior.distance(x, y) == 4}
    near = {(x, y): 2 for x, y in combinations(prior.INDICES, 2) if prior.distance(x, y) == 2}
    require(cells == far, "a crossed distance-four cell has the wrong multiplicity")
    require(row_pairs == near and column_pairs == near, "incorrect opposite-edge multiplicity")
    print(f"{len(fibres)} fibres, {len(far)} directed far cells counted four times, "
          f"{len(near)} near pairs per shore counted twice")


def check_plane():
    first = ["0000", "1200"]
    second = ["0111", "0222", "1011", "1122", "2022", "2112", "2121", "2211"]
    positions = {''.join(map(str, word)): i for i, word in enumerate(prior.WORDS)}
    star = Counter(prior.distance(positions[x], positions[y]) for x in first for y in second)
    require(star == {3: 8, 4: 8}, "unexpected cross distances")
    require(all(len({w[j] for w in first + second}) == 3 for j in range(4)), "missing local level")
    print("Example uses ten words, with eight cross pairs each at distances three and four")


def check_curvature(distance):
    endpoint = next(j for j in prior.INDICES if prior.distance(0, j) == distance)
    pivots = (0, endpoint)
    epsilon = -prior.sign(0, endpoint)
    positions = [(i, j) for i, j in product(prior.INDICES, repeat=2)
                 if i in pivots or j in pivots]
    curvature = Counter()
    for k in prior.INDICES:
        if k in pivots:
            continue
        slope = prior.sign(0, k) + epsilon * prior.sign(endpoint, k)
        for i, factor in ((0, 1), (endpoint, epsilon)):
            p, q = positions.index((k, i)), positions.index((i, k))
            curvature[p, q] = curvature[q, p] = factor * slope

    for phase in (1, -1):
        matrix = [[prior.entry(*row, *col) + phase * curvature[i, j]
                   for j, col in enumerate(positions)] for i, row in enumerate(positions)]
        prior.real_kernel(matrix, positions)
        for i, row in enumerate(matrix):
            off = [j for j, value in enumerate(row) if j != i and value]
            if not off:
                require(row[i] >= 2, "small singleton curvature")
                continue
            j, = off
            a, b, c = row[i], matrix[j][j], row[j]
            if a * b == c * c:
                require(a + b >= 2, "small nonzero curvature in a singular pair")
            else:
                require(min(a, b) >= 2 and (a - 2) * (b - 2) >= c * c,
                        "two-by-two curvature below two")
    print(f"Distance {distance}: both real transverse quadratic forms are at least two")


if __name__ == "__main__":
    check_fibres()
    check_plane()
    for distance in (2, 3, 4):
        check_curvature(distance)
