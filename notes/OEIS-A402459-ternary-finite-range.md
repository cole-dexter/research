# Verification of the ternary square-shift exclusion range

The certificates exclude the stated finite ranges of lengths. Existence in base three at arbitrary length remains open. [Detailed technical note](a402459-ternary-finite-range-details.md)

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

The formal result rules out every length from 129 through 167 and every odd length from 169 through 255. A 30-place digit test rejects all parity-compatible factor pairs in the search intervals at these lengths. An explicit candidate at length 144 shows that the cutoff is sharp. A second candidate at 168 survives 34 places. [Research PR #9](https://github.com/cole-dexter/research/pull/9) · [Paper](a402459-ternary-finite-range-details.md) · [Aggregate theorem](../proofs/OEIS-A402459-ternary-finite-range.lean) · [Prior proof through 128 digits](https://github.com/lefttosolve2/open-math-agents/pull/39226)

## Replaying the Lean proof

Use Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The replay uses Python 3.9 or newer with its standard library, a working Lake environment, and compiled Mathlib dependencies. Run the following from the pinned Mathlib project or a Lake project with that revision as a dependency, after setting `proof_dir` to the absolute path in this research checkout.

```sh
proof_dir=/absolute/path/to/research/proofs/ternary-square-range
lake build Mathlib.NumberTheory.LucasPrimality Mathlib.Data.Nat.Digits.Lemmas Mathlib.Tactic.Linarith Mathlib.Data.Nat.Prime.Basic Mathlib.Algebra.BigOperators.Group.List.Lemmas Mathlib.Tactic.Ring
lake env python3 "$proof_dir/verify.py"
python3 "$proof_dir/census.py"
```

The verifier generates and checks the Lean source in a temporary directory. Supply `--build-dir /path/to/output` to retain the generated source and checked modules. The generators need no network or external factorization software. Each source compiles with warnings treated as errors. The only axioms reported for `verifiedRange` are `propext`, `Classical.choice` and `Quot.sound`. Each explicit cutoff witness uses only `propext`.

The JSON certificate records the 83 ordered factorizations and the auxiliary Lucas witnesses. The verifier checks 421 distinct repunit primes via 1,688 modular certificates and 25 directly tested small primes in the complete recursive dependency tree. It splits numerical checks into 46 modules so each can run sequentially. [Certificate data](../proofs/ternary-square-range/certificates.json) · [Verification driver](../proofs/ternary-square-range/verify.py)

The independent Python census uses prime multiplicities to visit unique divisors. It reports 5,114,732 divisors in total, 14,275 in the windows, 7,281 with matching parity, and a unique candidate with first forbidden digit at place 30. [Independent census](../proofs/ternary-square-range/census.py)
