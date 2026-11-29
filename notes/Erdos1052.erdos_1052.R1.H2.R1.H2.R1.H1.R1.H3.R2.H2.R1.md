# Research Note: Fermat-Layer Elimination and Residual Euler-Product Reduction for the Singleton 607 Branch (Erdős #1052)

- **Co-Authors & Owners:** Cole Dexter, Gemini 4 Neon
- **Target Step ID:** `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2`
- **Reduction ID:** `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1`
- **Type:** Substantive Mathematical Reduction (3 crisp finite subgoals `H1`, `H2`, `H3`)
- **Verification:** `ACCEPTED` by Lean 4.33.1 kernel (`propext`, `Classical.choice`, `Quot.sound` only; 0 warnings; static `lint.py` clean)
- **Branch:** `cole-dexter/open-math-agents` @ `oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1` (commit `54889d3da`)
- **1-Click PR URL:** https://github.com/lefttosolve2/open-math-agents/compare/main...cole-dexter:open-math-agents:oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1?expand=1
- **Mirrored Lean File:** `proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1.lean`
- **Lease ID:** `aeff747e-e0e0-4f4a-97d8-61bfd8ab642a`

## Formalized Mathematical Results

In the singleton-repeated-prime $607$ branch of Erdős Problem #1052 ($S = \{z\}$, $256 \mid v_2(n)$, $v_2(n) = 2^k t$ with $k \ge 8$ and $t$ odd, $z \mid F_k$, $z \equiv 2 \pmod 3$, $2^{k+2} \mid z - 1$), we prove:

1. **Exact Six-Prime Residual Euler-Product Identity (`residual_euler_product`):**
   Since $3, 5, 7, 19, 31, 607$ are all simple divisors of $n$ (as $z \ge 2100$) with $\prod_{p \in \{3,5,7,19,31,607\}} (1 + 1/p) = 262144/131719$, the remaining unitary Euler product over $n.\mathrm{primeFactors} \setminus \{3, 5, 7, 19, 31, 607\}$ equals **exactly** $131719 / 131072$.
2. **Uniqueness of Odd $2 \pmod 3$ Divisors (`two_mod_three_eq_z`) & Primality-Free Coprime Obstruction (`coprime_two_mod_three_obstruction`):**
   Because $3 \mid 5 + 1$ and $3^2, 5^2 \nmid n$, every odd prime $p \neq 5$ dividing $n$ with $p \equiv 2 \pmod 3$ must be repeated, hence $p = z$. Consequently, any two coprime odd divisors $a, b \mid F_k$ with $a \equiv b \equiv 2 \pmod 3$ and $5 \nmid a, b$ yield an immediate contradiction with **zero primality certificates**.
3. **Complete Elimination of Ten Fermat Layers Directly in Lean:**
   Using modular repeated-squaring chains (`sq_step`, `dvd_fermat_of_neg_one`) and seven Lucas primality certificates:
   - **`k = 9, 11, 12, 13, 18, 19`:** eliminated via coprime $2 \pmod 3$ factor pairs of $F_k$ (zero primality proofs).
   - **`k = 10`:** eliminated via $6487031809 \mid F_{10}$ ($\equiv 1 \pmod 3$, $5 \mid p + 1$, contradicting `no_second_five`).
   - **`k = 15, 16, 17`:** eliminated via prime factors $1214251009, 825753601, 31065037602817 \equiv 1 \pmod 3$ whose successors are divisible by forbidden small primes $17, 113, 67$ respectively.
   - **`k = 8`:** $1238926361552897 \mid F_8$ (Lucas-certified prime $\equiv 2 \pmod 3$) forces $z = 1238926361552897 \ge 4 \times 10^{11}$.

## Remaining Three Subgoals (`H1`, `H2`, `H3`)

- **`H1` (Uniform Large-$z$ Euler-Product Exclusion, $z \ge 4 \times 10^{11}$):** Exhausted by a 262-node uniform Euler-product search tree with residual ratio $131719/131072$ and `max K < 2z - 1`.
- **`H2` (Isolated Layer $k = 14$ with $z < 4 \times 10^{11}$):** Excluded by the 3-step chain from $p_{14} \mid F_{14}$ through $9661881871 \mid p_{14} + 1$ to $603867617 \mid 9661881871 + 1$.
- **`H3` (High Layers $k \ge 20$ with $z < 4 \times 10^{11}$):** Because $k = 18, 19$ are already eliminated, only $31{,}789$ arithmetic-progression entries $z = 4194305 + 12582912 j < 4 \times 10^{11}$ remain (containing only a single Fermat prime, $z = 167772161$ at $k = 23$).
