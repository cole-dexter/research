"""Check the torus character constraint at four-qutrit qubit wedges."""

from itertools import combinations_with_replacement, product


def balanced(masks, signs):
    return all(
        sum(sign for mask, sign in zip(masks, signs) if mask & (1 << site)) == 0
        for site in range(4)
    )


def main():
    full = (1 << 4) - 1
    signed_relations = 0
    for masks in combinations_with_replacement(range(full + 1), 3):
        union = masks[0] | masks[1] | masks[2]
        for signs in product((-1, 1), repeat=3):
            if balanced(masks, signs):
                signed_relations += 1
                assert union in masks
                assert union != full or full in masks
    assert balanced((3, 3, 12, 12), (1, -1, 1, -1))
    print(f"{signed_relations} signed cubic relations passed; a four-mask quartic survives.")


if __name__ == "__main__":
    main()
