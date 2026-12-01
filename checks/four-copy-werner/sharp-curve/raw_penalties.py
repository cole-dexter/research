"""Check additional penalties paid by three raw PSD multipliers in Tomar's 0.49 archive.

Run with the original compressed certificate as the sole positional argument.
Requires NumPy and python-flint. No download or SDP solver is used.
"""

import argparse
import hashlib
import lzma
import pickle
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import lcm, prod
from pathlib import Path

import flint
import numpy as np


CERTIFICATE_SHA256 = '5e3d3b1c4434bd00b2b814f4c1be6086af78b48a93f0f202532db1c02554929d'
MOMENT_SCALE = 162**4
PIVOT_PRIME = 1_000_003
PERMUTATIONS = tuple(permutations(range(4)))
IDENTITY = (0, 1, 2, 3)
# Cycle types are 1^4, 2 1^2, 2^2, 3 1, 4.
CLASS_SIZES = (1, 6, 3, 8, 6)
CHARACTERS = {
    '4': (1, 1, 1, 1, 1),
    '31': (3, 1, -1, 0, -1),
    '22': (2, 0, 2, -1, 0),
    '211': (3, -1, -1, 0, 1),
}
UNITARY_DIMENSIONS = {
    3: {'4': 15, '31': 15, '22': 6, '211': 3},
    2: {'4': 5, '31': 3, '22': 1},
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


class CertificateReader(pickle.Unpickler):
    """The hash-pinned archive uses only these NumPy constructors."""

    def find_class(self, module, name):
        import numpy._core.multiarray

        allowed = {
            ('numpy._core.multiarray', '_reconstruct'): numpy._core.multiarray._reconstruct,
            ('numpy', 'ndarray'): np.ndarray,
            ('numpy', 'dtype'): np.dtype,
        }
        if (module, name) not in allowed:
            raise ValueError(f'unexpected pickle constructor {module}.{name}')
        return allowed[module, name]


def read_certificate(path):
    with path.open('rb') as raw:
        digest = hashlib.file_digest(raw, 'sha256').hexdigest()
    require(digest == CERTIFICATE_SHA256, f'unexpected archive member SHA-256: {digest}')
    with lzma.open(path, 'rb') as compressed:
        cert = CertificateReader(compressed).load()
    require((cert['k'], cert['d'], str(cert['t'])) == (4, 3, '49/100'), 'different SDP parameter')
    return cert


def slot_swap(i, j):
    perm = list(IDENTITY)
    perm[i], perm[j] = perm[j], perm[i]
    return tuple(perm)


def after(left, right):
    return tuple(left[right[i]] for i in range(4))


def schur_shape(key):
    return key.split('||f0_')[1].split('_')[0]


def character_multiplicity(shapes, label):
    total = 0
    for i, size in enumerate(CLASS_SIZES):
        total += size * CHARACTERS[label][i] * prod(CHARACTERS[shape][i] for shape in shapes)
    require(total % 24 == 0, 'nonintegral character multiplicity')
    return total // 24


def supported_dimension(shapes, two_and_two):
    result = character_multiplicity(shapes, '4') + character_multiplicity(shapes, '31')
    if two_and_two:
        result += character_multiplicity(shapes, '22')
    return result


def canonical(shapes):
    return tuple(sorted(shapes[:4])) + (shapes[4],)


def exact(array):
    return flint.fmpz_mat(array.tolist())


def pivot_columns(matrix):
    reduced = np.asarray(matrix % PIVOT_PRIME, dtype=np.int64).copy()
    indices = []
    for j in range(reduced.shape[1]):
        row = len(indices)
        if row == reduced.shape[0]:
            break
        nonzero = np.flatnonzero(reduced[row:, j])
        if not len(nonzero):
            continue
        source = row + nonzero[0]
        reduced[[row, source]] = reduced[[source, row]]
        inverse = pow(int(reduced[row, j]), -1, PIVOT_PRIME)
        reduced[row] = reduced[row] * inverse % PIVOT_PRIME
        reduced[row + 1:] = (
            reduced[row + 1:] - reduced[row + 1:, j, None] * reduced[row]
        ) % PIVOT_PRIME
        indices.append(j)
    return indices


def kronecker(factors):
    result = np.ones((1, 1), dtype=np.int64)
    for factor in factors:
        bound = int(abs(result).max()) * int(abs(factor).max())
        require(bound < 2**52, 'Kronecker product exceeds the integer budget')
        result = np.kron(result, factor)
    return result


def validate_local_modules(certificate):
    """Verify the archived embeddings span exactly their named highest-weight spaces."""
    checked = set()
    for key, matrix in certificate['modules'].items():
        if '||' not in key:
            continue
        n = int(key[0])
        shape = schur_shape(key)
        degree = CHARACTERS[shape][0]
        weight = tuple(map(int, shape)) + (0,) * (n - len(shape))
        words = list(product(range(n), repeat=4))
        index = {word: j for j, word in enumerate(words)}
        basis = np.asarray(matrix, dtype=np.int64)
        require(basis.shape == (n**4, degree) and abs(basis).max() <= 1, 'invalid local basis')
        require(exact(basis).rank() == degree, 'wrong highest-weight dimension')
        for j, word in enumerate(words):
            if np.any(basis[j]):
                require(tuple(word.count(i) for i in range(n)) == weight, 'wrong weight')
        for i in range(n - 1):
            raised = np.zeros_like(basis)
            for j, word in enumerate(words):
                for position, value in enumerate(word):
                    if value == i + 1:
                        target = word[:position] + (i,) + word[position + 1:]
                        raised[index[target]] += basis[j]
            require(not np.any(raised), 'local raising operator does not annihilate basis')
        checked.add((n, shape))
    expected = {(n, shape) for n, shapes in UNITARY_DIMENSIONS.items() for shape in shapes}
    require(checked == expected, 'missing local highest-weight space')


def module_grams(certificate):
    @lru_cache(maxsize=None)
    def gram(key, perm):
        dimension = int(key[0])
        basis = np.asarray(certificate['modules'][key], dtype=np.int64)
        words = tuple(product(range(dimension), repeat=4))
        index = {word: i for i, word in enumerate(words)}
        permuted = [index[tuple(word[j] for j in perm)] for word in words]
        require(len(words) * int(abs(basis).max())**2 < 2**52, 'module Gram overflow')
        return basis.T @ basis[permuted]

    return gram


def trace_observable(stabilizer, numerator, all_grams, letters):
    unlike = [slot_swap(i, j) for i, j in combinations(range(4), 2) if letters[i] != letters[j]]
    result = len(unlike) * numerator.copy()
    for r in stabilizer:
        for swap in unlike:
            result -= all_grams[after(r, swap)]
    return result, len(unlike)


def cut_observable(keys, stabilizer, numerator, local_gram, letters):
    a_slots = [i for i, letter in enumerate(letters) if letter == 'a']
    pairs = list(combinations(a_slots, 2))
    require(bool(pairs), 'cut observable needs two a slots')
    denominator = 3 * len(pairs)
    result = denominator * numerator.copy()
    for r in stabilizer:
        for i, j in pairs:
            joined = after(r, slot_swap(i, j))
            # The three two-by-two cuts give one whole-system swap and all six half-swaps.
            result += 3 * kronecker([
                local_gram(key, joined if site < 4 else r) for site, key in enumerate(keys)
            ])
            for half in combinations(range(4), 2):
                result -= kronecker([
                    local_gram(key, joined if site in half else r) for site, key in enumerate(keys)
                ])
    return result, denominator


def multiplier_gram(keys, blocks, local_gram, rows):
    dimensions = tuple(len(local_gram(key, IDENTITY)) for key in keys)
    site_permutations = [
        perm + (4,) for perm in PERMUTATIONS if all(keys[i] == keys[perm[i]] for i in range(4))
    ]
    den = lcm(*(int(b['Wden'])**2 * int(b['zden']) for b in blocks))
    answer = flint.fmpz_mat(rows.nrows(), rows.nrows())
    for block in blocks:
        W = np.asarray(block['W'], dtype=object)
        Z = exact(np.asarray(block['Zint'], dtype=object))
        scale = den // (int(block['Wden'])**2 * int(block['zden']))
        for pi in site_permutations:
            permuted = W.reshape(dimensions + (W.shape[1],)).transpose(pi + (5,)).reshape(W.shape)
            V = rows * exact(permuted)
            answer += (V * Z * V.transpose()) * scale
    return answer, den, len(site_permutations)


def check_family(certificate, local_gram, word, observable, penalty):
    letters = word.split()
    slot_stabilizer = [
        r for r in PERMUTATIONS if all(letters[r[i]] == letters[i] for i in range(4))
    ]
    two_and_two = letters.count('a') == 2
    groups = defaultdict(list)
    for block in certificate['blocks']:
        if tuple(block['rows']) == (word,):
            groups[tuple(block['modules'])].append(block)

    # Trace defect sees [31] and, for aabb only, [22]. A cut may also see [4].
    def needed(shapes):
        if observable == 'cut':
            return supported_dimension(shapes, two_and_two)
        return supported_dimension(shapes, two_and_two) - character_multiplicity(shapes, '4')

    expected = set()
    for physical in combinations_with_replacement(UNITARY_DIMENSIONS[3], 4):
        for auxiliary in UNITARY_DIMENSIONS[2]:
            shapes = physical + (auxiliary,)
            if needed(shapes):
                expected.add(canonical(shapes))
    supplied = {canonical(tuple(map(schur_shape, keys))) for keys in groups}
    require(expected <= supplied, 'a possibly active Schur type is absent')

    sectors, max_order, smallest_cap = 0, 0, None
    for keys, blocks in groups.items():
        shapes = tuple(map(schur_shape, keys))
        if not needed(shapes):
            continue
        grams = {r: kronecker([local_gram(k, r) for k in keys]) for r in PERMUTATIONS}
        # Every integer sum below uses at most 300 terms of this size, including repeated terms.
        max_term = max(int(abs(g).max()) for g in grams.values())
        mixed_bound = prod(max(int(abs(local_gram(k, r)).max()) for r in PERMUTATIONS) for k in keys)
        require(300 * max(max_term, mixed_bound) < 2**62, 'permutation sum exceeds int64')
        supported = sum(grams[r] for r in slot_stabilizer)
        pivots = pivot_columns(supported)
        n = supported_dimension(shapes, two_and_two)
        require(len(pivots) == n, 'modular dimension differs from the exact character dimension')
        if observable == 'trace':
            target, qden = trace_observable(slot_stabilizer, supported, grams, letters)
        else:
            target, qden = cut_observable(keys, slot_stabilizer, supported, local_gram, letters)
        Q = exact(target[np.ix_(pivots, pivots)])
        require(Q == Q.transpose(), 'target form is not symmetric')
        if Q.is_zero():
            continue
        gram, den, site_stabilizer = multiplier_gram(keys, blocks, local_gram, exact(supported[pivots]))
        orbit_size = 24 // site_stabilizer
        D = prod(UNITARY_DIMENSIONS[int(key[0])][shape] for key, shape in zip(keys, shapes))
        weight = Fraction(len(slot_stabilizer) * site_stabilizer * den * D * orbit_size, qden)
        factor = weight * penalty
        difference = gram * (MOMENT_SCALE * factor.denominator) - Q * factor.numerator
        coefficients = difference.charpoly().coeffs()
        require(all(v * (-1)**(n - i) > 0 for i, v in enumerate(coefficients)),
                f'failed strict PSD test: {word}, {observable}, {shapes}')
        for i in range(n):
            if Q[i, i] > 0:
                bound = Fraction(int(gram[i, i]) * MOMENT_SCALE, int(Q[i, i])) / weight
                if smallest_cap is None or bound < smallest_cap:
                    smallest_cap = bound
        sectors += 1
        max_order = max(max_order, n)

    require(smallest_cap is not None, 'no nonzero test was performed')
    # The display bound is rounded upwards from an exact fraction by integer division.
    scaled = smallest_cap * 10**13
    cap_units = -(-scaled.numerator // scaled.denominator)
    print(f'{word}, {observable}: certified {penalty}, {sectors} sectors, max order {max_order}, '
          f'diagonal cap <= {cap_units}/10^13')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, help='cert_k4_d3_t49_100.pkl.xz from the archive')
    parser.add_argument('--trace-caps', action='store_true', help='also check the separate aaab/aabb trace caps')
    args = parser.parse_args()
    certificate = read_certificate(args.certificate)
    validate_local_modules(certificate)
    gram = module_grams(certificate)
    tests = [
        ('b b b a', 'trace', Fraction(7, 10**7)),
        ('a a a b', 'cut', Fraction(1, 10**6)),
        ('a a b b', 'cut', Fraction(5, 10**7)),
    ]
    if args.trace_caps:
        tests.extend((word, 'trace', Fraction(1, 10**7)) for word in ('a a a b', 'a a b b'))
    for word, observable, penalty in tests:
        check_family(certificate, gram, word, observable, penalty)


if __name__ == '__main__':
    main()
