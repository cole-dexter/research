"""Compute the maximum Hamming minus Levenshtein distance for a fixed word.

Cole Dexter and GPT 6.2 Astra. See papers/three-run-hamming-levenshtein.md.
Symbols are compared for equality. The target alphabet has at least two symbols.
"""

from collections import deque
from itertools import groupby


def append_run(previous, word, symbol, length):
    """Weighted alignment scores against all target prefixes after a source run."""
    unequal = [0]
    for letter in word:
        unequal.append(unequal[-1] + (letter != symbol))

    size = len(word)
    result = [0] * (size + 1)
    long_window = deque()
    short_window = deque()
    last_saturated = -1

    for end in range(size + 1):
        # Splits through last_saturated offer at least length unequal letters.
        while (last_saturated < end
               and unequal[last_saturated + 1] <= unequal[end] - length):
            last_saturated += 1
        best = previous[last_saturated] + 2 * length if last_saturated >= 0 else 0

        # Longer suffixes with fewer than length unequal letters.
        split = end - length
        if split >= 0:
            score = previous[split] - unequal[split]
            while long_window and long_window[-1][1] <= score:
                long_window.pop()
            long_window.append((split, score))
        while long_window and long_window[0][0] <= last_saturated:
            long_window.popleft()
        if long_window:
            best = max(best, length + unequal[end] + long_window[0][1])

        # Short suffixes contribute every available position.
        score = previous[end] - end - unequal[end]
        while short_window and short_window[-1][1] <= score:
            short_window.pop()
        short_window.append((end, score))
        while short_window[0][0] <= split:
            short_window.popleft()
        result[end] = max(best, end + unequal[end] + short_window[0][1])

    return result


def maximum_gap(word):
    """Return the exact maximum gap in O(n*r) time and O(n) space for r runs."""
    previous = [0] * (len(word) + 1)
    for symbol, run in groupby(word):
        length = sum(1 for _ in run)
        previous = append_run(previous, word, symbol, length)
    return previous[-1] - len(word)


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="Treat each Unicode code point as one symbol")
    print(maximum_gap(parser.parse_args().word))
