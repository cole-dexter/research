"""Compare the two defect-four counts to direct classification and exact gaps.

The small-alphabet enumeration uses ordinary integer arithmetic, independently
expanding the rational factors in the paper as coefficient arrays.
"""

from math import comb

from run_gap import maximum_gap


def table_counts(alphabet_size, limit):
    s = alphabet_size

    # A first doubled letter, including any alternating prefix and suffix.
    prefix = [0 if i < 2 else s * (i - 1) * (s - 1)**(i - 2)
              for i in range(limit + 1)]
    spacings = [0, 0] + [(s - 1) * (s - 2)**(i - 2) for i in range(2, limit + 1)]

    # Distinct-end spacing series with denominator
    # (1 - (s-2)z)(1 + z + (s-2)z^2) = 1 + (3-s)z - (s-2)^2 z^3.
    different = [0] * (limit + 1)
    for i in range(2, limit + 1):
        different[i] = (s - 1 if i in (2, 3) else 0) + (s - 3) * different[i - 1]
        if i >= 3:
            different[i] += (s - 2)**2 * different[i - 3]

    def convolution(a, b):
        return [sum(a[k] * b[i-k] for k in range(i+1)) for i in range(limit+1)]

    def at_least_two(factor):
        tail = [1] + [0] * limit
        for i in range(1, limit + 1):
            tail[i] = sum(factor[k] * tail[i-k] for k in range(2, i+1))
        return convolution(prefix, convolution(factor, convolution(factor, tail)))

    low_runs = at_least_two(spacings)
    for n in range(6, limit + 1):
        low_runs[n] += s * (s-1)**(n-3) * comb(n-1, 2)
    return low_runs, at_least_two(different)


def convenient(word):
    # Exactly the disjoint doubled blocks of the core must be all repeated pairs.
    # All other segments are scattered (successive letters unequal).
    starts = [i for i in range(len(word)-1) if word[i] == word[i+1]]
    if len(starts) < 3:
        return False
    for first, second in zip(starts, starts[1:]):
        if first + 2 > second or word[first] == word[second]:
            return False
        spacer = word[first+2:second]
        if spacer and (spacer[0] == word[first] or spacer[-1] == word[second]):
            return False
        if len(spacer) >= 2 and (spacer[1] == word[first] or spacer[-2] == word[second]):
            return False
        if any(spacer[i] == spacer[i+2] for i in range(len(spacer)-2)):
            return False
    return True


def canonical_words(n, alphabet_size):
    # Generate the equality pattern once; multiply by the number of injections
    # of the letters it uses into the named alphabet.
    def extend(word, used, count):
        if len(word) == n:
            yield tuple(word), count
            return
        for letter in range(used):
            word.append(letter)
            yield from extend(word, used, count)
            word.pop()
        if used < alphabet_size:
            word.append(used)
            yield from extend(word, used+1, count * (alphabet_size - used))
            word.pop()
    yield from extend([], 0, 1)


def main():
    for s, maximum_length in [(2, 13), (3, 10), (4, 9), (5, 8)]:
        gaps, augmented = table_counts(s, maximum_length)
        for n in range(6, maximum_length + 1):
            gap_count = augmentation_count = number = 0
            for word, count in canonical_words(n, s):
                number += count
                if maximum_gap(word) == n-4:
                    gap_count += count
                if convenient(word):
                    augmentation_count += count
            if (number, gap_count, augmentation_count) != (s**n, gaps[n], augmented[n]):
                raise AssertionError((n, s, gap_count, gaps[n], augmentation_count, augmented[n]))
            print(f"n={n}, alphabet={s}: gap {n-4} count {gap_count}, augmentation count {augmentation_count}")


if __name__ == "__main__":
    main()
