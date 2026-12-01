"""Compare the physical two-site compression with its exact factorization (SymPy)."""

from itertools import product

from sympy import I, Matrix, Rational, eye, kronecker_product, simplify


def physical_operator(parameter):
    bell = Matrix([1, 0, 0, 1])
    one_site = eye(4) - parameter * bell * bell.H
    interleaved = kronecker_product(one_site, one_site)
    # Change factor ordering from A1 B1 A2 B2 to A1 A2 B1 B2.
    indices = [
        8 * alice1 + 4 * bob1 + 2 * alice2 + bob2
        for alice1, alice2, bob1, bob2 in product(range(2), repeat=4)
    ]
    return interleaved.extract(indices, indices)


def plane_frame(coefficients):
    return Matrix([[1, 0], [0, coefficients[0]], [0, coefficients[1]], [0, 0]])


def predicted_determinant(parameter, left, right):
    keep = 1 - parameter
    weight = Matrix([
        [1, 0, 0, 0],
        [0, keep**2, parameter**2, 0],
        [0, parameter**2, keep**2, 0],
        [0, 0, 0, 1],
    ])
    pair = kronecker_product(left, right)
    overlap = (left.H * right)[0]
    return (keep**2 - parameter**2 * overlap * overlap.conjugate()) * (pair.H * weight * pair)[0]


def main():
    spin_flip = Matrix([[0, -1], [1, 0]])
    flip_bob = kronecker_product(spin_flip, spin_flip)
    parameters = [Rational(0), Rational(3, 8), Rational(4979, 10000), Rational(1, 2)]
    vectors = [
        Matrix([1, 0]), Matrix([0, 1]), Matrix([3, 4 * I]) / 5,
        Matrix([3 * I, 4]) / 5, Matrix([12, 5]) / 13,
    ]
    tested = 0
    for parameter in parameters:
        physical = physical_operator(parameter)
        for left, right in product(vectors, repeat=2):
            embedding = kronecker_product(plane_frame(left), flip_bob * plane_frame(right))
            actual = (embedding.H * physical * embedding).det()
            if simplify(actual - predicted_determinant(parameter, left, right)) != 0:
                raise ArithmeticError((parameter, left, right))
            tested += 1
    print(f"{tested} complex rational plane compressions agree exactly with the two-site formula")


if __name__ == "__main__":
    main()
