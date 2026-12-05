"""Verify the nine weighted shadow flows and three exact polygon examples.
Run python3 -B checks/planar-triangulation/homothetic_density.py from the project directory.
"""
from collections import deque


class Dinic:
    def __init__(self, n):
        self.graph = [[] for _ in range(n)]

    def edge(self, x, y, cap):
        forward = [y, cap, len(self.graph[y])]
        backward = [x, 0, len(self.graph[x])]
        self.graph[x].append(forward)
        self.graph[y].append(backward)

    def reachable(self, start):
        distance = [-1] * len(self.graph)
        distance[start] = 0
        queue = deque([start])
        while queue:
            x = queue.popleft()
            for y, capacity, _ in self.graph[x]:
                if capacity and distance[y] == -1:
                    distance[y] = distance[x] + 1
                    queue.append(y)
        return distance

    def max_flow(self, source, sink, available):
        flow = 0
        while flow < available:
            distance = self.reachable(source)
            if distance[sink] < 0:
                break
            index = [0] * len(self.graph)

            def augment(x, demand):
                if x == sink:
                    return demand
                while index[x] < len(self.graph[x]):
                    edge = self.graph[x][index[x]]
                    y, capacity, reverse = edge
                    if capacity and distance[y] == distance[x] + 1:
                        delta = augment(y, min(demand, capacity))
                        if delta:
                            edge[1] -= delta
                            self.graph[y][reverse][1] += delta
                            return delta
                    index[x] += 1
                return 0

            while flow < available:
                amount = augment(source, available-flow)
                if not amount:
                    break
                flow += amount
        return flow


def rank(l, total):
    return [(x, y, total-x-y) for x in range(l) for y in range(l)
            if 0 <= total-x-y < l]


def weight(v):
    return 1 + int(min(v) > 0)


def below(v, u):
    return all(x <= y for x, y in zip(v, u))


def solve(l, k):
    upper = rank(l, l+k)
    lower = rank(l, l)
    supply = l*l
    capacity = l*l + 2*k*(l-k)
    total = sum(supply*weight(u) for u in upper)
    source = len(lower) + len(upper)
    sink = source + 1
    graph = Dinic(sink+1)
    arcs = []
    for i, u in enumerate(upper):
        graph.edge(source, i, supply*weight(u))
        for j, v in enumerate(lower):
            if below(v, u):
                y = len(upper)+j
                arcs.append((i, j, len(graph.graph[i])))
                graph.edge(i, y, total+1)
    for j, v in enumerate(lower):
        graph.edge(len(upper)+j, sink, capacity*weight(v))
    flow = graph.max_flow(source, sink, total)
    # Independently read and validate every positive internal arc from its
    # reverse residual capacity; the routes are a primal certificate.
    dispatched = [0]*len(upper)
    received = [0]*len(lower)
    for i, j, slot in arcs:
        y, _, reverse = graph.graph[i][slot]
        sent = graph.graph[y][reverse][1]
        if not (sent >= 0 and below(lower[j], upper[i])):
            raise AssertionError("invalid route")
        dispatched[i] += sent
        received[j] += sent
    if not (sum(dispatched) == sum(received) == flow
            and all(a <= supply*weight(u) for a, u in zip(dispatched, upper))
            and all(a <= capacity*weight(v) for a, v in zip(received, lower))):
        raise AssertionError("primal certificate invalid")
    if flow != total:
        raise AssertionError("unsatisfied zero-class upper demand")
    return total


def example():
    from coarse_triangle_samples import loss, residues, sites, sums
    d, group = residues((1, 0), (4, 13))
    for k, l, modulus in [(2, 7, 7), (4, 11, 5), (2, 13, 31)]:
        a, full, target = [sites(h, d, group) for h in (k, l, k + l)]
        b = {p for p in full if max(p) == l*d or (p[0]+3*p[1]+11*p[2]) % modulus == 0}
        c = sums(a, b)
        t_a, t_b = k*k*d, l*l*d-loss(full, b)
        missing = loss(target, c)
        t_c = (k+l)**2*d-missing
        if not (t_a+2 < t_b and (l-k)**2*t_b < l*l*t_a):
            raise AssertionError("sample outside the stated density window")
        if l*l*missing > (l*l+2*k*(l-k))*loss(full, b):
            raise AssertionError("deficit bound failed")
        if not (t_c-t_a-t_b >= 0 and (t_c-t_a-t_b)**2 >= 4*t_a*t_b):
            raise AssertionError("triangulation inequality failed")
        print(f"scale {l}/{k}: counts {t_a}, {t_b}, {t_c}; missing output sites {len(target-c)}")


if __name__ == "__main__":
    for l in range(3, 8):
        for k in range(1, (l-1)//2+1):
            total = solve(l, k)
            print(f"l={l}, k={k}: all {total} units of weighted demand delivered")
    example()
