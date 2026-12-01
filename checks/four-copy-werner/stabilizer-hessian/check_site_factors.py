"""Find the common one-site identity in each heavy stabilizer contact's Weyl support."""
from collections import Counter

import numpy as np

import certify


def main():
    totals = Counter()
    for stabilizer in certify.lagrangians():
        syndromes = certify.bracket(stabilizer, certify.V)
        for (offset, _, mass), representative in certify.zero_profiles(stabilizer):
            sector = np.all(syndromes == syndromes[:, representative, None], axis=0)
            labels = certify.V[sector]
            if len(labels) != 27:
                raise ArithmeticError("A stabilizer coset must have 27 Weyl labels")
            if 4 not in mass:
                if offset != 0 or mass != (0, 1, 1) or np.any(labels[:, 3:]):
                    raise ArithmeticError("Unexpected light support")
                totals["neutral light"] += 1
                continue

            heavy_position = mass.index(4)
            identity = ((certify.RES_SH[sector] + heavy_position) % 3 == 0) & (
                (certify.RES_CL[sector] + offset) % 3 == 0)
            shared_sites = np.all(identity, axis=0)
            if np.count_nonzero(shared_sites) != 1:
                raise ArithmeticError("Expected exactly one common identity site")
            totals["heavy", offset, int(np.flatnonzero(shared_sites)[0])] += 1

    expected = {("heavy", offset, site): 36 for offset in (0, 1) for site in range(4)}
    expected["neutral light"] = 1
    if totals != expected:
        raise ArithmeticError(dict(totals))
    print("Heavy contacts with a shared identity site, in site order 1 to 4:")
    for offset in (0, 1):
        print("offset", offset, [totals["heavy", offset, site] for site in range(4)])
    print("Neutral Fourier contacts:", totals["neutral light"])


if __name__ == "__main__":
    main()
