"""Expand arithmetic certificates into Lean proofs of primality for each row."""
# Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

import json
import sys
from pathlib import Path


def prime_proof(p, witnesses):
    if p <= 100:
        return [f"theorem p{p} : Nat.Prime {p} := by decide +kernel", ""]

    generator, factors = witnesses[str(p)]
    factor_list = ", ".join(map(str, factors))
    proof = [
        f"theorem p{p} : Nat.Prime {p} := by",
        f"  apply certified_prime {p} {generator} {p.bit_length()} [{factor_list}]",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · intro q hq",
        "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq",
        "    rcases hq with " + " | ".join(["rfl"] * len(factors)),
    ]
    proof.extend(f"    · exact p{q}" for q in factors)
    proof.extend(["  · decide +kernel", "  · decide +kernel", ""])
    return proof


def row_theorem(length, factors):
    factor_list = ", ".join(map(str, factors))
    result = [
        f"theorem factors{length} : ∀ p ∈ [{factor_list}], Nat.Prime p := by",
        "  intro p hp",
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
        "  rcases hp with " + " | ".join(["rfl"] * len(factors)),
    ]
    result.extend(f"  · exact p{q}" for q in factors)
    return result


def generate(data, output):
    witnesses = data["lucas_witnesses"]
    proved = set()
    previous = "PrimeCertificates"
    for length, factors in sorted(data["repunit_factors"].items(), key=lambda kv: int(kv[0])):
        lines = [
            "import " + previous,
            "",
            "set_option maxRecDepth 4096",
            "namespace TernaryRange.VerifiedPrimes",
            "",
        ]

        def add(p):
            if p in proved:
                return
            if p > 100:
                for q in sorted(set(witnesses[str(p)][1])):
                    add(q)
            lines.extend(prime_proof(p, witnesses))
            proved.add(p)

        for p in sorted(set(factors)):
            add(p)
        lines.extend(row_theorem(length, factors))
        lines.extend(["", "end TernaryRange.VerifiedPrimes"])
        previous = f"Primes{length}"
        (output / f"{previous}.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    source = Path(__file__).resolve().parent
    certificates = json.loads((source / "certificates.json").read_text())
    generate(certificates, Path(sys.argv[1]))
