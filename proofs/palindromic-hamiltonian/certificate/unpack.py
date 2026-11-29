"""Expand the binary S4 counting certificate into small standalone Lean modules."""

import argparse
import hashlib
import lzma
import struct
from pathlib import Path


ROW_COUNT = 295796
EDGE_COUNT = 1367248
PACKED_SHA256 = "196e73d3c95340b6f2aa8eae2f8c76fa859df9c612cc5dc2a1b8fcaad75f2abf"
NAMESPACE = "PalindromeHamiltonian.Certificate.Data"


def read_certificate(path):
    compressed = path.read_bytes()
    if hashlib.sha256(compressed).hexdigest() != PACKED_SHA256:
        raise ValueError("unexpected certificate digest")
    data = memoryview(lzma.decompress(compressed))
    if data[:8] != b"S4DAGv1\0" or struct.unpack_from("<II", data, 8) != (ROW_COUNT, EDGE_COUNT):
        raise ValueError("unexpected certificate header")
    split_at = 16 + 12 * ROW_COUNT
    if len(data) != split_at + 5 * EDGE_COUNT:
        raise ValueError("incorrect certificate length")
    rows = [state + (edge_span << 56)
            for state, edge_span in struct.iter_unpack("<QI", data[16:split_at])]
    edges = [int.from_bytes(data[i:i + 5], "little") for i in range(split_at, len(data), 5)]
    return rows, edges


def write_module(path, imports, body, *, preamble=(), spaced=False):
    with path.open("w", encoding="utf-8") as f:
        for name in imports:
            print(f"import {name}", file=f)
        for line in preamble:
            print(line, file=f)
        print(f"namespace {NAMESPACE}", file=f)
        if spaced:
            print(file=f)
        print(body.rstrip("\n"), file=f)
        print(f"end {NAMESPACE}", file=f)
        if spaced:
            print(file=f)


def lookup_tree(expressions, offset):
    if len(expressions) == 1:
        return expressions[0]
    width = 1 << ((len(expressions) - 1).bit_length() - 1)
    left = lookup_tree(expressions[:width], offset)
    right = lookup_tree(expressions[width:], offset + width)
    return f"(if i < {offset + width} then {left} else {right})"


def lookup_table(output, prefix, numbers, bits, modules):
    per_word, words_per_file = 64, 256
    words = []
    for start in range(0, len(numbers), per_word):
        fields = numbers[start:start + per_word]
        if any(field >= 1 << bits for field in fields):
            raise ValueError("field exceeds its bit width")
        words.append(hex(sum(field << (j * bits) for j, field in enumerate(fields))))

    functions = []
    for start in range(0, len(words), words_per_file):
        mod = f"{prefix}{start // words_per_file}"
        modules.append(mod)
        function = mod[0].lower() + mod[1:]
        tree = lookup_tree(words[start:start + words_per_file], start)
        write_module(output / f"{mod}.lean", ["Std"], f"noncomputable def {function} (i : Nat) : Nat := {tree}")
        functions.append(f"{function} p")
    accessor = prefix.lower()
    return f"""private noncomputable def {accessor}Page (p : Nat) : Nat :=
  let i := p / {words_per_file}
  {lookup_tree(functions, 0)}
noncomputable def {accessor} (i : Nat) : Nat := ({accessor}Page (i / {per_word}) >>> ({bits}*(i % {per_word}))) % {1 << bits}
"""


def write_packed(output, rows, edges):
    modules = []
    row_lookup = lookup_table(output, "Entry", rows, 82, modules)
    edge_lookup = lookup_table(output, "Link", edges, 34, modules)
    body = row_lookup + edge_lookup + f"""
noncomputable def rows (i : Nat) : CertRow :=
  let x := entry i
  ⟨(x >>> 26) % 16,(x >>> 24)%4,x%16777216,(x >>> 30)%67108864⟩
noncomputable def edgeAt (i : Nat) : CertEdge :=
  let x := link i
  ⟨(x >>> 29)%32,(x >>> 19)%32,(x >>> 24)%32,x%524288⟩
noncomputable def edges (i : Nat) : List CertEdge :=
  let p := entry i >>> 56
  (List.range (p%32)).map (fun j => edgeAt (p/32+j))
def rowCount : Nat := {len(rows)}
"""
    write_module(output / "Packed.lean", ["CertLocal", *modules], body, preamble=[""])
    return modules


def prove_intervals(lines, start, count, step, leaf, join_prefix="join"):
    if count <= step:
        return leaf(start, count)
    width = step
    while width * 2 < count:
        width *= 2
    left = prove_intervals(lines, start, width, step, leaf, join_prefix)
    right = prove_intervals(lines, start + width, count - width, step, leaf, join_prefix)
    name = f"{join_prefix}{start}x{count}"
    lines.append(f"private theorem {name} : Good {start} {count} := joinWindows {left} {right}")
    return name


def write_leaf_group(output, mod, start, size, name, fast, segmented=False):
    lines = []
    options = ["set_option maxRecDepth 50000", "set_option maxHeartbeats 0"]
    rule = "good_of_fast" if fast else "good_of_pass"
    leaf_prefix = "g" if segmented else "leaf"

    def leaf(i, count):
        label = f"{leaf_prefix}{i}"
        lines.append(f"private theorem {label} : Good {i} {count} := {rule} (by decide +kernel)")
        return label

    conclusion = prove_intervals(lines, start, size, 16, leaf, "j" if segmented else "join")
    lines.append(f"theorem {name} : Good {start} {size} := {conclusion}")
    write_module(output / f"{mod}.lean", ["PacketFast" if fast else "PacketWindows"],
                 "\n".join(lines), preamble=options, spaced=segmented)


def write_proof(output):
    # Preserve the exact leaf grouping and join order of the original kernel run.
    job_modules = []
    outer_modules = []
    for start in range(0, ROW_COUNT, 2048):
        count = min(2048, ROW_COUNT - start)
        number = start // 2048
        mod = f"Pass{number}"
        outer_modules.append(mod)
        if number < 9:
            write_leaf_group(output, mod, start, count, f"good{start}", number >= 5)
        else:
            sub_modules = []
            for offset in range(start, start + count, 512):
                sub = f"Segment{offset}"
                sub_modules.append(sub)
                job_modules.append(sub)
                write_leaf_group(output, sub, offset, min(512, start + count - offset),
                                 f"seg{offset}", True, segmented=True)
            lines = []
            root = f"seg{start}"
            for offset in range(start + 512, start + count, 512):
                width = min(offset + 512 - start, count)
                label = f"j{start}x{width}"
                lines.append(f"private theorem {label} : Good {start} {width} := joinWindows {root} seg{offset}")
                root = label
            lines.append(f"theorem good{start} : Good {start} {count} := {root}")
            write_module(output / f"{mod}.lean", sub_modules, "\n".join(lines), spaced=True)
        job_modules.append(mod)

    lines = []
    root = prove_intervals(lines, 0, ROW_COUNT, 2048, lambda i, _: f"good{i}")
    lines.extend([
        "theorem s4_hamiltonian_decimal :",
        "    (hamiltonWords (G:=FourLetters) 11).card = 764135616 :=",
        f"  (s4_decimals_of_pass {root}).1",
        "",
        "theorem s4_orbit_decimal :",
        "    Nat.card (WordOrbits FourLetters 11) = 31838984 :=",
        f"  (s4_decimals_of_pass {root}).2",
        "",
        "#print axioms s4_hamiltonian_decimal",
        "#print axioms s4_orbit_decimal",
    ])
    write_module(output / "PacketAll.lean", ["FinalDecimal", *outer_modules], "\n".join(lines))
    return job_modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    rows, edges = read_certificate(Path(__file__).with_name("s4-dag.xz"))
    tables = write_packed(args.output, rows, edges)
    proofs = write_proof(args.output)
    (args.output / "data-modules.txt").write_text("\n".join(tables) + "\n")
    (args.output / "proof-modules.txt").write_text("\n".join(proofs) + "\n")


if __name__ == "__main__":
    main()
