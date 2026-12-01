"""Independent row-by-row weighted alignment replay for the run transfer."""
from itertools import product
from random import Random

from run_gap import maximum_gap


def letterwise_gap(word):
    scores = [0] * (len(word) + 1)
    for source in word:
        row = [0]
        for i, target in enumerate(word):
            row.append(max(row[-1], scores[i + 1],
                           scores[i] + 1 + (source != target)))
        scores = row
    return scores[-1] - len(word)


def verify():
    small = 0
    for alphabet, limit in (("ab", 12), ("abc", 8)):
        for length in range(limit + 1):
            for word in product(alphabet, repeat=length):
                if maximum_gap(word) != letterwise_gap(word):
                    raise ValueError(word)
                small += 1

    rng = Random(1261)
    for _ in range(400):
        runs = [(rng.choice("abcd"), rng.randrange(1, 20))
                for _ in range(rng.randrange(1, 13))]
        word = "".join(letter * repeat for letter, repeat in runs)
        if maximum_gap(word) != letterwise_gap(word):
            raise ValueError(runs)
    print(f"Matched letterwise scores for {small} exhaustive words and 400 seeded run examples.")


if __name__ == "__main__":
    verify()
