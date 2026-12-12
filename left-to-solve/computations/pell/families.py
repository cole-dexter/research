"""Generate a list of sufficient progression certificates for A260896."""
import json
from math import gcd, sqrt
from pathlib import Path


def pell(n, modulus):
    """Return the coefficients of (1 + sqrt(2))^n modulo modulus."""
    x, y = 1, 0
    a, b = 1, 1
    while n:
        if n & 1:
            x, y = (x*a + 2*y*b) % modulus, (x*b + y*a) % modulus
        a, b = (a*a + 2*b*b) % modulus, (2*a*b) % modulus
        n //= 2
    return x, y


def integral(J, a, b, d, modulus):
    x, y = pell(d, modulus)
    p, q = 1, 0
    z = (J+1)*(-b)**J
    for j in reversed(range(J)):
        p, q = (p*x + 2*q*y) % modulus, (p*y + q*x) % modulus
        z += 2*p*(j+1)*(-b)**j*a**(J-j)
    return z % modulus == 0


def classes(J, a, b):
    """Lift the numerator test from modulus a^2 to a^(J+2)."""
    R = 2
    while pell(R, a) != (1, 0):
        R += 2
    residues = list(range(0, R, 2))
    for k in range(2, J+3):
        m = a**k
        residues = [d for d in residues if integral(J, a, b, d, m)]
        if not residues or k == J+2:
            break
        step = next(i for i in range(1, a+1) if pell(R*i, m) == (1, 0))
        residues = [d + s*R for s in range(step) for d in residues]
        R *= step
    return residues, R


def offsets(J, a, b):
    # Floating point only selects candidates. verify.py uses rational arithmetic.
    q = b/a
    c = abs(J*q**(J-1) - (J+2)*q**(J+1))
    u = 1 + sqrt(2)
    return [e for e in range(-7, 16, 2)
            if 4*sqrt(2)*u**e - c*u**(2*e) - 2*q > 1e-7]


def certificates():
    for J in range(2, 21):
        for a in range(3, J+2, 2):
            if (J+1) % a:
                continue
            for b in range(1, a, 2):
                if gcd(a, b) > 1:
                    continue
                es = offsets(J, a, b)
                if not es:
                    continue
                for signed_b in (-b, b):
                    residues, R = classes(J, a, signed_b)
                    for d in residues:
                        for e in es:
                            yield [(J+1)*R//2, ((J+1)*d+e-1)//2, J, a, signed_b, d, e]


if __name__ == '__main__':
    rows = list(certificates())
    dest = Path(__file__).with_name('residues.json')
    dest.write_text('[\n' + ',\n'.join(json.dumps(row) for row in rows) + '\n]\n')
    print('Generated', len(rows), 'progressions')
