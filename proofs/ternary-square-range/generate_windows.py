"""Produce small kernel computations and combine them with verifyWindow_join."""
# Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

from functools import cache
from math import isqrt, prod


def row_declarations(length, primes):
    repunit = (3**length - 1) // 2
    lower = isqrt(repunit // 6) + 1
    upper = isqrt(repunit // 4)
    suffix = [prod(primes[index:]) for index in range(len(primes) + 1)]
    assert suffix[0] == repunit

    @cache
    def tree_size(index, selected):
        if selected > upper or selected * suffix[index] < lower or index == len(primes):
            return 1
        return 1 + tree_size(index + 1, selected) + tree_size(index + 1, selected * primes[index])

    declarations = []

    @cache
    def emit(index, selected):
        split = tree_size(index, selected) > 1400
        if split:
            left = emit(index + 1, selected)
            right = emit(index + 1, selected * primes[index])
        name = f"checked{length}" if index == 0 else f"segment{length}_{len(declarations)}"
        factors = ",".join(map(str, primes[index:]))
        access = "" if index == 0 else "private "
        lines = [
            f"{access}theorem {name} :",
            f"    verifyWindow 30 {repunit} {lower} {upper}",
            f"      [{factors}] {selected} {suffix[index]} = true := by",
        ]
        if split:
            lines.append(f"  exact verifyWindow_join _ _ _ _ _ _ _ _ {left} {right}")
        else:
            lines.append("  decide +kernel")
        declarations.append("\n".join(lines))
        return name

    emit(0, 1)
    return declarations


def generate(rows, output):
    groups = [
        ("Checked129To143", range(129, 144)),
        ("Checked144", [144]),
        ("Checked145To160", range(145, 161)),
        ("Checked161To167", range(161, 168)),
        ("CheckedOdd169To255", range(169, 256, 2)),
    ]
    modules = []
    for group, lengths in groups:
        declarations = []
        for length in lengths:
            declarations.extend(row_declarations(length, rows[str(length)]))

        if group == "Checked129To143":
            parts = [declarations]
        else:
            declarations = [text.removeprefix("private ") for text in declarations]
            parts = [declarations[i : i + 55] for i in range(0, len(declarations), 55)]

        previous = "WindowCore"
        for index, part in enumerate(parts, start=1):
            name = group if index == len(parts) else f"{group}Part{index}"
            lines = [
                f"import {previous}", "",
                "-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.",
                "namespace TernaryRange", "",
                "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
                "\n\n".join(part), "", "end TernaryRange",
            ]
            (output / f"{name}.lean").write_text("\n".join(lines) + "\n")
            modules.append(name)
            previous = name
    return modules
