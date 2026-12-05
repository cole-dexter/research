"""Exact sumset counts for two homothetic pairs of sparse lattice seeds."""
from check_shared_difference import interiors, output


def triangle(side):
    return {(x, y) for x in range(side + 1) for y in range(side - x + 1)}


def iterates(seed, limit):
    powers = [{(0, 0)}]
    for _ in range(limit):
        powers.append(output(powers[-1], seed))
    return powers


def tau(points):
    return len(points) + len(interiors(points)) - 2


def run(parallel):
    side_a, side_b = 3, 4
    seed_a = {p for p in triangle(side_a) if sum(p) != side_a - 1}
    seed_b = {p for p in triangle(side_b)
              if (sum(p) if parallel else p[0]) != side_b - 1}
    limit = 5
    powers_a = iterates(seed_a, limit)
    powers_b = iterates(seed_b, limit)
    for k in range(1, limit + 1):
        for l in range(1, limit + 1):
            side = k * side_a + l * side_b
            actual = output(powers_a[k], powers_b[l])
            total = tau(actual)
            if parallel:
                assert actual == {p for p in triangle(side) if sum(p) != side - 1}
                assert total == side * side - 2 * side + 2
            else:
                assert actual <= triangle(side)
                assert total > side * side - 2 * side + 2
            left, right = tau(powers_a[k]), tau(powers_b[l])
            gain = total - left - right
            assert gain >= 0 and gain * gain >= 4 * left * right
    print(f"Checked {limit**2} exponent pairs, parallel missing rows = {parallel}")


def check_mixed_seeds():
    # The two difference lattices have index two. Together they generate Z².
    first = {(0, 0), (2, 0), (0, 1)}
    second = {(0, 0), (1, 0), (0, 2)}
    first_powers = iterates(first, 6)
    second_powers = iterates(second, 6)

    def mixture(index):
        return output(first_powers[index[0]], second_powers[index[1]])

    weights = [(1, 3), (2, 2), (3, 1)]
    for x in weights:
        for y in weights:
            left, right = mixture(x), mixture(y)
            total = mixture((x[0] + y[0], x[1] + y[1]))
            assert total == output(left, right)
            gain = tau(total) - tau(left) - tau(right)
            assert gain >= 0 and gain * gain >= 4 * tau(left) * tau(right)
    print("Checked nine pairs of mixtures of seeds with distinct difference lattices")


if __name__ == "__main__":
    run(True)
    run(False)
    check_mixed_seeds()
