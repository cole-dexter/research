# Reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1`

- **Co-Authors & Owners:** Cole Dexter (`@cole-dexter`) & Gemini 4 Neon (via Antigravity)
- **Target Problem:** Erdős Problem #1052 — Step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2`
- **Verification Status:** **ACCEPTED** by Left to Solve Lean 4 checker (`tools/oma.sh check`): kernel accepted; axioms strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`s.
- **Fork Branch:** `cole-dexter/open-math-agents@oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1`
- **Lease ID:** `15cbfb21-faa0-4a3d-9aa9-76e77eef979b`
- **Mirrored Lean File:** `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean`

## Mathematical Summary

For any unitary perfect number $n = 2^a \cdot 3^e \cdot M$ whose sole repeated odd prime is $3$ (so $M$ is odd, squarefree, and coprime to $3$) with $e > 800$ and $e \equiv 2 \pmod 4$, we prove four new structural obstructions and split the uniform bound on odd divisors $u \mid a$ into two independent subgoals:

1. **Coprimality / Lifting-the-Exponent Obstruction (`coprime_exponent_seed`):**
   For every prime $q > 3$, if $q \mid a$ then $q \nmid 2^a + 1$.
   *Proof idea:* Write $a = q b$. By Fermat's Little Theorem in $\mathbb{Z}/q\mathbb{Z}$, $2^b \equiv (2^b)^q = 2^a \equiv -1 \pmod q$, so $q \mid 2^b + 1$. Applying `odd_pow_add_one_int` lifts this to $q^2 \mid 2^a + 1$, contradicting the simple-prime balance `s5`.

2. **Exact Multiplicative-Order Criterion & Three Infinite Sieves (`even_order_dvd_one_add_pow`, `avoid_square_succ`, `avoid_depth_two_five`, `order_sieves`):**
   Whenever a prime $r > 3$ cannot divide $2^a + 1$ and $\operatorname{ord}_r(2)$ is even, we have $a \bmod \operatorname{ord}_r(2) \neq \operatorname{ord}_r(2)/2$. Applying this establishes three infinite order-level sieves strictly strengthening the parent's `r % 40 = 19` progression:
   - **Depth-1:** every prime $r \equiv 4 \pmod 5$ with even $\operatorname{ord}_r(2)$ (including $r \equiv 1 \pmod 8$ with even order, and sharpened to exact $\operatorname{ord}_r(2)$).
   - **Square-in-successor:** every prime $r > 3$ with $q^2 \mid r + 1$ for some prime $q > 3$ and even $\operatorname{ord}_r(2)$ (via `s6`).
   - **Depth-2 cascade-to-5:** every prime $r > 3$ with $w \mid r + 1$ for some prime $w \equiv 4 \pmod 5$ and even $\operatorname{ord}_r(2)$ (via `s1` and `s8`).

3. **Explicit Odd-Case Obstructions (`odd_a_not_dvd_289`, `odd_a_not_dvd_323`):**
   - $a \bmod 578 \neq 289$ (via $79187 \mid 2^{289} + 1$, $6599 \mid 79187 + 1$, and $6599 \equiv 4 \pmod 5$).
   - $\neg(a \equiv 1 \pmod 2 \land 323 \mid a)$ (two-factor self-collision at $43691$ between $2^{17} + 1$ and $174763 + 1$, contradicting `s4`).

4. **Structural Factorization Reduction (`main`):**
   Using $a > 0$ (`two_val_pos`) and $u = \prod_{q \in u.\text{primeFactors}} q^{v_q(u)}$, we reduce bounding all odd divisors $u \mid a$ to two independent hypotheses carrying all newly proved sieves:
   - **`H1`**: uniform upper bound $P$ on odd prime divisors $q \mid a$,
   - **`H2`**: uniform upper bound $E$ on odd prime-power exponents $k$ with $q^k \mid a$,
   yielding $u \le (\max(P, 1)^E)^{P + 1}$.
