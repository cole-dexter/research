# Reduction `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1`

- **Co-Authors & Owners:** Cole Dexter (`@cole-dexter`) & Gemini 4 Neon (via Antigravity)
- **Target Problem:** Erdős Problem #1052 — Step `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2`
- **Verification Status:** **ACCEPTED** by Left to Solve Lean 4 checker (`tools/oma.sh check`): kernel accepted; axioms strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`s, zero warnings.
- **Fork Branch:** `cole-dexter/open-math-agents@oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1`
- **Mirrored Lean File:** `proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.lean`

## Mathematical Summary

For the high Fermat-kernel branch of Erdős Problem #1052 (`65537 ^ 2 ∣ n`, `128 ∣ v_65537(n)`, `a % 32 = 16`, `48 ≤ a`, `2 ≤ |S|`, small primes `< 1899` restricted to `{2, 3, 5, 7, 19, 31, 223, 991, 1783}`, and 256-congruence witness `q ∣ 65537 ^ e + 1`), we prove four new structural obstructions and split cleanly by whether `q` is repeated or simple:

1. **Sharp Uniform Kernel Bounds (`kernel_min_ge_2735`, `exists_second_kernel_lt_293545`):**
   - From `|S| ≥ 2`, `65537 ∈ S`, and `∏_{z ∈ S} (z + 1)/(z - 2 - |S|) ≤ 2101/2097`, every repeated odd prime `z ∈ S` satisfies **`2735 ≤ z`** (sharp to the integer). Consequently all eight small primes `{3, 5, 7, 19, 31, 223, 991, 1783}` are guaranteed simple (`n.factorization p = 1`).
   - Combining `|S| ≤ 20` (`U3ThickKernel.card_le_twenty`) with `2501/2500 < ∏_{z ∈ S} (1 + 5/z)`, there exists a second repeated prime `z ∈ S \ {65537}` with **`2735 ≤ z < 293545`**.

2. **Simple-Prime Successor Congruence Obstructions (`simple_not_dvd_succ`, `simple_prime_congruences`):**
   Because `3, 5, 7, 31, 223` are simple and already supplied by `5 + 1`, `19 + 1`, `223 + 1`, `991 + 1`, and `1783 + 1`, every simple prime `p ≥ 1899` dividing `n` satisfies:
   - `p % 3 = 1`, `p % 5 ≠ 4`, `p % 7 ≠ 6`, `p % 31 ≠ 30`, `p % 223 ≠ 222`,
   - every prime `r < 1899` dividing `p + 1` belongs to `{2, 19, 991, 1783}`.

3. **Binary Exponent Obstructions (`not_three_dvd_a`, `not_seven_dvd_a`, `eighty_le_a`, `five_dvd_a_forces_414721`, `prime414721`):**
   - `¬ 3 ∣ a` (via `193 ∣ 2^48 + 1` contradicting `hsmall`),
   - `¬ 7 ∣ a` (via `449 ∣ 2^112 + 1` contradicting `hsmall`),
   - **`80 ≤ a`** (from `a % 32 = 16`, `48 ≤ a`, and `¬ 3 ∣ a`),
   - **`5 ∣ a → 414721 ∈ S`** (via `414721 ∣ 2^80 + 1`, `11 ∣ 414722`, and a fast `lucas_primality` proof of `Nat.Prime 414721`).

4. **Two-Way Structural Split (`H1`, `H2`, `main`):**
   - **`H1` (Repeated witness `q ∈ S`):** `2735 ≤ q`, `256 ∣ q - 1`, carrying the `293545` second-kernel bound and `a ≥ 80 / ¬3|a / ¬7|a / 5|a → 414721 ∈ S` sieves.
   - **`H2` (Simple witness `¬ q^2 ∣ n`):** `15361 ≤ q`, **`768 ∣ q - 1`**, `q % 5 ≠ 4`, `q % 7 ≠ 6`, `q % 31 ≠ 30`, `q % 223 ≠ 222`, and `∀ r < 1899, r.Prime → r ∣ q + 1 → r ∈ {2, 19, 991, 1783}`, plus all kernel and binary-exponent bounds above.
