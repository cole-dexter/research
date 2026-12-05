"""Exact replay for the self-profile inequality, using only the standard library."""

from itertools import product
from random import Random


def above(points, a, b, c):
    """The middle plotted point is strictly above the chord from a to c."""
    return (points[b] - points[a]) * (c - a) > (points[c] - points[a]) * (b - a)


def lower_contacts(values):
    vertices = []
    for k in range(len(values)):
        while len(vertices) >= 2:
            a, b = vertices[-2:]
            if (values[b] - values[a]) * (k - a) < (values[k] - values[a]) * (b - a):
                break
            vertices.pop()
        vertices.append(k)
    contacts = set(vertices)
    for a, b in zip(vertices, vertices[1:]):
        for k in range(a + 1, b):
            if (values[k] - values[a]) * (b - a) == (values[b] - values[a]) * (k - a):
                contacts.add(k)
    return sorted(contacts)


def verify(values):
    n = len(values) - 1
    sums = [set() for _ in range(2 * n + 1)]
    for i, a in enumerate(values):
        for j, b in enumerate(values):
            sums[i + j].add(a + b)
    minima = [min(row) for row in sums]
    contacts = lower_contacts(values)
    sum_contacts = set(lower_contacts(minima))
    missing = n + 1 - len(contacts)
    sum_missing = 2 * n + 1 - len(sum_contacts)
    central = [values[k // 2] + values[(k + 1) // 2] for k in range(2 * n + 1)]
    ranks = [sum(w < center for w in row) for row, center in zip(sums, central)]
    generated = set()
    extras = 0

    def add_ticket(k, value):
        assert (k, value) not in generated
        assert value in sums[k] and value < central[k]
        generated.add((k, value))

    for left, right in zip(contacts, contacts[1:]):
        assert 2 * left in sum_contacts and left + right in sum_contacts
        indices = list(range(left, right + 1))
        while len(indices) > 2:
            for j in range(1, len(indices) - 1):
                a, b, c = indices[j - 1 : j + 2]
                if above(values, a, b, c):
                    add_ticket(a + c, values[a] + values[c])
                    indices.pop(j)
                    break
            else:
                raise AssertionError("No ear found")
        for k in range(2 * left + 1, 2 * right):
            if k != left + right and k in sum_contacts:
                add_ticket(k, minima[k])
                extras += 1

    assert len(generated) == missing + extras
    assert sum_missing == 2 * missing - extras
    phi = 2 * sum(ranks) + sum_missing - 4 * missing
    assert phi >= extras
    return phi, extras


def main():
    if not __debug__:
        raise RuntimeError("Run without Python's optimize flag.")
    tested = 0
    for length in range(2, 10):
        for values in product(range(3), repeat=length):
            verify(values)
            tested += 1
    rng = Random(461123)
    for _ in range(250):
        n = rng.randrange(2, 50)
        v = [rng.randrange(-200, 201) for i in range(n + 1)]
        verify(v)
    for n in range(2, 45):
        assert verify([0] + [2**i - 1 for i in range(1, n)] + [0]) == (0, 0)
    print(
        f"{tested} ternary profiles, 250 signed integer profiles, 43 dyadic equality cases passed."
    )


if __name__ == "__main__":
    main()
