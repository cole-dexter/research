"""Exact arithmetic for equations (1), (2) and (3) of MathOverflow 155087.

No dependencies. Coefficient checks use Z[q]/(q^(B+1)). Why the finite
checks suffice is explained in the accompanying note.
"""


def check(p):
    B = {7: 14, 13: 182}[p]
    one = [1] + [0] * B
    zero = [0] * (B + 1)

    def add(a, b, factor=1):
        return [u + factor * v for u, v in zip(a, b)]

    def multiply(a, b):
        c = zero.copy()
        for i, u in enumerate(a):
            if u:
                for j in range(B + 1 - i):
                    c[i + j] += u * b[j]
        return c

    def powers(a, highest):
        result = [one]
        for _ in range(highest):
            result.append(multiply(result[-1], a))
        return result

    def quotient(N, r):
        # (eta(Nz)/eta(z))^r = q^s prod_{N does not divide j} (1-q^j)^(-r).
        assert ((N - 1) * r) % 24 == 0
        s = (N - 1) * r // 24
        a = zero.copy()
        a[s] = 1
        for j in range(1, B + 1):
            if j % N:
                for _ in range(r):
                    # Divide by 1-q^j using the recurrence for its coefficients.
                    for k in range(j, B + 1):
                        a[k] += a[k - j]
        return a

    if p == 7:
        x = powers(quotient(49, 1), 7)
        m = quotient(7, 4)
        F = zero
        for j, a in enumerate([1, 7, 21, 49, 147, 343, 343], 1):
            F = add(F, x[j], a)
        for j, a in enumerate([1, 5, 7], 1):
            F = add(F, multiply(x[j], m), 7 * a)
        F = add(F, multiply(m, m), -1)
    else:
        x = powers([13 * a for a in quotient(169, 2)], 13)
        m = powers(quotient(13, 2), 14)
        C = [1165, 9604, 27272, 41140, 39182, 25660, 12086,
             4180, 1064, 196, 25, 2]
        F = zero
        partial = zero
        for n in range(1, 14):
            partial = add(partial, x[n])
            factor = 1 if n == 13 else 13 * C[n - 1]
            F = add(F, multiply(partial, m[13 - n]), factor)
        F = add(F, m[14], -13)
    for k, coefficient in enumerate(F):
        if coefficient:
            raise ArithmeticError(f'p={p}, coefficient of q^{k} is {coefficient}')
    print(f'p={p}: all coefficients of q^0 through q^{B} vanish')


def check_sextic():
    """Certify the factor degrees after specialization v=2, over F_13 and F_19."""
    # Coefficients are stored in ascending order, with [] denoting zero.
    F = [-64, 8, -80, 0, 20, -128, 1]
    Q = [2, 1, -4, 7, -1, 1]

    def trim(a, p):
        a = [c % p for c in a]
        while a and not a[-1]:
            a.pop()
        return a

    def remainder(a, b, p):
        a = trim(a, p)
        while len(a) >= len(b):
            factor = a[-1] * pow(b[-1], -1, p)
            offset = len(a) - len(b)
            for i, c in enumerate(b):
                a[i + offset] -= factor * c
            a = trim(a, p)
        return a

    def irreducible(f, p):
        f = trim(f, p)
        for d in range(1, (len(f) - 1) // 2 + 1):
            # Any irreducible factor of degree d divides X^(p^d)-X.
            a = [0, -1] + [0] * (p**d - 2) + [1]
            b = f
            while b:
                a, b = b, remainder(a, b, p)
            if len(a) != 1:
                raise ArithmeticError(f'nonconstant gcd modulo {p} for d={d}')

    product = [6 * a + b for a, b in zip(Q + [0], [0] + Q)]
    if trim(product, 19) != trim(F, 19):
        raise ArithmeticError('incorrect factorization modulo 19')
    irreducible(F, 13)
    irreducible(Q, 19)
    print('v=2: factor degrees 6 modulo 13 and 1,5 modulo 19')


if __name__ == '__main__':
    check(7)
    check(13)
    check_sextic()
