"""Exact Fourier calculations for the matched four-qutrit parity sector."""

from itertools import combinations, permutations, product


def distance(x, y):
    return sum(i != j for i, j in zip(x, y))


def dot(x, y):
    return sum(i * j for i, j in zip(x, y)) % 3


def principal(matrix, indices, shift=0):
    return [[matrix[i][j] - shift * (i == j) for j in indices] for i in indices]


def determinant(matrix):
    """Bareiss elimination with row pivoting."""
    matrix = [row[:] for row in matrix]
    size = len(matrix)
    sign = denominator = 1
    for col in range(size - 1):
        pivot = next((i for i in range(col, size) if matrix[i][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
            sign = -sign
        diagonal = matrix[col][col]
        for i in range(col + 1, size):
            for j in range(col + 1, size):
                numerator = diagonal * matrix[i][j] - matrix[i][col] * matrix[col][j]
                matrix[i][j], remainder = divmod(numerator, denominator)
                if remainder:
                    raise ArithmeticError("nonintegral determinant step")
        denominator = diagonal
    return sign * matrix[-1][-1]


def is_psd(matrix):
    """Fraction-free Schur complements with positive diagonal pivots."""
    previous = 1
    while matrix:
        if any(row[i] < 0 for i, row in enumerate(matrix)):
            return False
        pivot = next((i for i, row in enumerate(matrix) if row[i] > 0), None)
        if pivot is None:
            return not any(any(row) for row in matrix)
        keep = [i for i in range(len(matrix)) if i != pivot]
        diagonal = matrix[pivot][pivot]
        reduced = []
        for i in keep:
            row = []
            for j in keep:
                numerator = diagonal * matrix[i][j] - matrix[i][pivot] * matrix[pivot][j]
                value, remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("nonintegral Schur complement")
                row.append(value)
            reduced.append(row)
        matrix, previous = reduced, diagonal
    return True


def fourier_matrix(words):
    """Build the comparator in physical coordinates and check its frequency graph."""
    weights = [distance(w, words[0]) for w in words]
    lookup = {}
    spectrum = []
    for c in words:
        def transform(values):
            coefficients = [0, 0, 0]
            for w, value in zip(words, values):
                coefficients[dot(c, w)] += value
            if coefficients[1] != coefficients[2]:
                raise ArithmeticError("nonreal Fourier coefficient")
            return coefficients[0] - coefficients[1]

        sums = [transform([int(w == j) for w in weights]) for j in (3, 4)]
        expected = {0: (8, 6), 2: (2, 0), 3: (-1, -3), 4: (-4, 3)}
        if tuple(sums) != expected[distance(c, words[0])]:
            raise ArithmeticError("incorrect displacement transform")
        lookup[c] = 8 * sums[0] + 16 * sums[1] - 4
        spectrum.append(transform([(-1)**w for w in weights]))
    if sorted(set(spectrum)) != [-4, 2, 8, 11]:
        raise ArithmeticError("incorrect diagonal spectrum")

    matrix = [[12 * (x == y) + 1 - 6 * (distance(x, y) == 3)
               for y in words] for x in words]
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            difference = tuple((b - a) % 3 for a, b in zip(x, y))
            if lookup[difference] != 12 * matrix[i][j]:
                raise ArithmeticError("frequency graph disagrees with physical multiplier")
    return matrix


def check_large_examples(words, matrix):
    cases = [
        ((0, 1, 1, 1), lambda x: x**5 * (x-18) * (x*x-36*x+216)**6),
        ((1, 1, 2, 2), lambda x: x**4 * (x-6)**5 * (x-18)**4 * (x-24)**4 * (x-36)),
    ]
    for normal, polynomial in cases:
        selected = [i for i, word in enumerate(words) if dot(word, normal) != 0]
        if len(selected) != 18:
            raise ArithmeticError("incorrect frequency cosets")
        for x in range(-19, 0):
            # In even dimension det(N - xI) = det(xI - N).
            if determinant(principal(matrix, selected, x)) != polynomial(x):
                raise ArithmeticError("incorrect characteristic polynomial")
    print("two characteristic polynomials of degree 18 verified")


def check_small_minors(words, matrix):
    expected_minima = {0: [13, 144, 972, 10368, 58320, 0],
                       1: [12, 119, 578, 5253, 11560],
                       2: [11, 96, 256, 1664]}
    for shift, expected in expected_minima.items():
        for size, claimed in enumerate(expected, 1):
            minimum = None
            count = zeros = 0
            for tail in combinations(range(1, len(words)), size - 1):
                value = determinant(principal(matrix, (0,) + tail, shift))
                minimum = value if minimum is None else min(minimum, value)
                zeros += value == 0
                count += 1
            if minimum != claimed or (size == 6 and (count, zeros) != (65780, 32)):
                raise ArithmeticError("incorrect principal-minor census")
        print("shift", shift, "minimum determinants", expected)
    example = [0, 1, 2, 12, 13, 24, 25]
    if determinant(principal(matrix, example)) != -2985984:
        raise ArithmeticError("incorrect seven-mode obstruction")
    print("negative order-seven minor on", [words[i] for i in example])


def check_largest(words, matrix):
    index = {word: i for i, word in enumerate(words)}
    symmetries = [[index[tuple((sign * word[j]) % 3 for j in perm)] for word in words]
                  for sign in (1, -1) for perm in permutations(range(4))]
    translations = [[index[tuple((a - b) % 3 for a, b in zip(x, y))]
                     for x in words] for y in words]
    seen = set()
    orbits = total = schur = 0
    for tail in combinations(range(1, len(words)), 7):
        missing = (0,) + tail
        mask = sum(1 << i for i in missing)
        total += 1
        if mask in seen:
            continue
        orbits += 1
        for anchor in missing:
            translated = [translations[anchor][i] for i in missing]
            for symmetry in symmetries:
                seen.add(sum(1 << symmetry[i] for i in translated))
        selected = [i for i in range(len(words)) if not ((mask >> i) & 1)]
        minor = principal(matrix, selected)
        if sum(map(sum, minor)) >= 0:
            schur += 1
            if is_psd(minor):
                raise ArithmeticError("positive order-19 principal submatrix")
    if (len(seen), total, orbits, schur) != (657800, 657800, 1984, 113):
        raise ArithmeticError("incomplete complement orbit census")
    print("order-19 census:", total, "anchored complements,", orbits, "orbits,", schur, "Schur tests")


def main():
    words = [w for w in product(range(3), repeat=4) if sum(w) % 3 == 0]
    matrix = fourier_matrix(words)
    check_large_examples(words, matrix)
    check_small_minors(words, matrix)
    check_largest(words, matrix)


if __name__ == "__main__":
    main()
