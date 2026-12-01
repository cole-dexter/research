"""Replay the Miklós–Post family with Python's standard library."""

from argparse import ArgumentParser
from functools import reduce
from math import lcm


def prime_divisors(value):
    prime = 2
    while prime * prime <= value:
        if value % prime == 0:
            yield prime
            while value % prime == 0:
                value //= prime
        prime += 1
    if value > 1:
        yield value


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def published_seed(lanes):
    b = 4 * lanes - 1
    length = lanes * (b + 1)
    suffix = ''.join('0' * j + '1' * (b - j) for j in range(1, lanes))
    return bytes(int(c) for c in suffix.rjust(length, '1'))


def winning_prefix(seed, taps, length):
    history = bytearray(seed)
    a, b, c = taps
    for _ in range(length):
        history.append(1 ^ (history[-a] & history[-b] & history[-c]))
    return history[len(seed):]


def check_direct_period(seed, taps, expected):
    # Take a full period plus a full recurrence state. A repeated state
    # establishes the period forever. Rule out all proper divisors by witnesses.
    word = winning_prefix(seed, taps, expected + max(taps))
    require(word[:max(taps)] == word[expected:], "initial output states differ")
    for prime in prime_divisors(expected):
        period = expected // prime
        require(
            any(word[t] != word[(t + period) % expected] for t in range(expected)),
            f"smaller period {period} survives",
        )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=40)
    args = parser.parse_args()
    require(args.max_n >= 1, "--max-n must be positive")
    direct = []
    lane_count = 0
    for n in range(1, args.max_n + 1):
        b = 4 * n - 1
        factors = [2 * i * b + 1 for i in range(1, n + 1)]
        seed = published_seed(n)
        for residue, factor in enumerate(factors):
            check_direct_period(seed[residue::n], (1, b, b + 1), factor)
            lane_count += 1
        period = n * reduce(lcm, factors)
        if n <= 3:
            check_direct_period(seed, (n, n * b, n * (b + 1)), period)
            direct.append(period)
        if n <= 5:
            print(f'n={n} lane periods={factors} combined period={period}')
    print(f'{lane_count} recurrence periods verified for 1 <= n <= {args.max_n}')
    print(f'global recurrence periods directly verified: {direct}')


if __name__ == '__main__':
    main()
