"""Finite checks of the two ordinary metric dimensions and the rooted-ear estimate."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

import networkx as nx


def signatures(graph):
    """Encode the landmarks that distinguish each pair, separately by type."""
    distances = dict(nx.all_pairs_shortest_path_length(graph))
    vertices = list(graph)
    result = []
    for objects in ([(x,) for x in vertices], list(graph.edges)):
        vectors = [[min(distances[s][x] for x in obj) for s in vertices] for obj in objects]
        separators = set()
        for a, b in combinations(vectors, 2):
            separators.add(sum(1 << s for s, x, y in zip(vertices, a, b) if x != y))
        result.append(separators)
    return result


def resolves(separators, mask):
    return all(mask & pair for pair in separators)


def dimension(graph, separators):
    sizes = (mask.bit_count() for mask in range(1 << len(graph)) if resolves(separators, mask))
    return min(sizes)


def petals(lengths):
    graph = nx.Graph()
    label = 1
    for length in lengths:
        nx.add_cycle(graph, [0, *range(label, label + length - 1)])
        label += length - 1
    return graph


def theta(lengths):
    graph = nx.Graph()
    label = 2
    for length in lengths:
        nx.add_path(graph, [0, *range(label, label + length - 1), 1])
        label += length - 1
    return graph


def predicted_graphs(max_order):
    # Recognize the classified examples by explicit isomorphism, independently of distances.
    examples = [[], []]
    for count in range(2, (max_order - 1) // 2 + 1):
        for lengths in combinations_with_replacement(range(3, max_order + 1), count):
            if 1 + sum(x - 1 for x in lengths) > max_order:
                continue
            graph = petals(lengths)
            examples[1].append(graph)
            if all(x % 2 == 0 for x in lengths):
                examples[0].append(graph)
    for p in range(2, max_order + 1):
        for q in (p, p + 2):
            if 2 * p + q - 1 <= max_order:
                examples[0].append(theta((p, p, q)))
    examples[1].append(theta((1, 2, 2)))
    for p in (2, 3):
        for q in range(p, p + 3):
            if 2 * p + q - 1 <= max_order:
                examples[1].append(theta((p, p, q)))
    return examples


def check_atlas(atlas):
    counts = Counter()
    examples = predicted_graphs(7)
    for graph in atlas:
        if not graph or not nx.is_connected(graph) or min(dict(graph.degree).values()) < 2:
            continue
        counts['eligible'] += 1
        rank = graph.number_of_edges() - len(graph) + 1
        strong_case = rank >= 3 and nx.is_biconnected(graph)
        counts['rank>=3 biconnected'] += strong_case
        for metric, separated in enumerate(signatures(graph)):
            actual = dimension(graph, separated)
            expected_equality = any(nx.is_isomorphic(graph, example) for example in examples[metric])
            assert (actual == 2 * rank - 1) == expected_equality, (graph.name, metric, actual)
            assert rank == 1 or actual <= 2 * rank - 1
            assert not strong_case or actual <= 2 * rank - 2
            counts[('vertex', 'edge')[metric] + ' equality'] += expected_equality
    return counts


def check_ears(atlas):
    counts = Counter()
    for old in atlas:
        if not 2 <= len(old) <= 5 or not nx.is_connected(old):
            continue
        counts['old graphs'] += 1
        n = len(old)
        old_signatures = signatures(old)
        old_resolvers = [[s for s in range(1 << n) if resolves(pairs, s)]
                         for pairs in old_signatures]
        for u in old:
            for v in old:
                if u == v:
                    continue
                d = nx.shortest_path_length(old, u, v)
                for length in range(max(2, d), 8):
                    large = old.copy()
                    path = [u, *range(n, n + length - 1), v]
                    nx.add_path(large, path)
                    middle = 1 << path[length // 2]
                    counts['oriented ears'] += 1
                    for j, pairs in enumerate(signatures(large)):
                        for s in old_resolvers[j]:
                            if s & (1 << u):
                                assert resolves(pairs, s | middle), (old.name, path, s, j)
                                counts[('vertex', 'edge')[j] + ' rooted sets'] += 1
    return counts


def check_petals():
    counts = Counter()
    for a in range(3, 13):
        for b in range(3, 13):
            graph = petals((a, b))
            tests = signatures(graph)
            for u in range(1, a):
                for direction in (1, -1):
                    forward_length = u if direction == 1 else a - u
                    if forward_length > a - forward_length:
                        continue
                    opposite = a - 1 if direction == 1 else 1
                    for landmark in (a, a + b - 2):
                        mask = (1 << u) | (1 << opposite) | (1 << landmark)
                        assert all(resolves(pairs, mask) for pairs in tests), (a, b, u, mask)
                        counts['prescribed triples'] += 1
            counts['ordered petal lengths'] += 1
    return counts


if __name__ == '__main__':
    graphs = nx.graph_atlas_g()
    print('atlas entries', len(graphs))
    for check in (check_atlas(graphs), check_ears(graphs), check_petals()):
        print(dict(check))
