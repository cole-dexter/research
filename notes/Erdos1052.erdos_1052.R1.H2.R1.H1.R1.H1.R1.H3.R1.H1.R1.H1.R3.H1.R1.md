# Erdős Problem #1052 — $W_q$-Descendant Obstructions & 2-Adic Cross-Coupling Reduction (`R3.H1.R1`)

- **Co-Authors & Owners:** Cole Dexter (`@cole-dexter`) and Gemini 4 Neon (Antigravity)
- **Target Step:** `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1`
- **Reduction ID:** `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1`
- **Lean Verification:** `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound` (0 errors, 0 warnings)
- **Lean File:** `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1.lean`

## Main Theorems Proved

1. **Universal Indicator-Weight Cap (`indicator_weight_le_one`):**
   Using `ThreeWeight.weight_exists` with `W 2 = 0`, `W 3 = 0`, and indicator toll `toll_q(p) = [p = q]` for any prime $q > 3$, every admissible pair $(a, e)$ satisfies
   $$W_q(2^a + 1) + W_q(3^e + 1) \le 1, \qquad W_q(q) \ge 1.$$
2. **Eleven Primitive $W_q$-Descendant Congruence Exclusions on $e$ (`new_e_exclusions`):**
   Using divisibility monotonicity of $W_q$ and odd-quotient cyclotomic divisibility ($m \equiv d \pmod{2d} \implies b^d + 1 \mid b^m + 1$), we prove $e \not\equiv d \pmod{2d}$ for all
   $$d \in \{6, 8, 9, 10, 12, 14, 15, 17, 21, 33, 39\},$$
   none of which are implied by the parent exclusion set $\{502, \dots, 797\}$. In particular, $e \not\equiv 8 \pmod{16}$ eliminates the $v_2(e) = 3$ layer completely via $193 \mid 3^8 + 1$ and $193 + 1 = 2 \cdot 97$, $97 + 1 = 2 \cdot 7^2 \implies W_7(3^8 + 1) \ge 2$.
3. **Cross-Coupling Obstructions Between $a$ and $e$:**
   - **Via $W_5$ (`cross_w5_of_e_mod4_eq2`):** $e \equiv 2 \pmod 4 \implies a \not\equiv 2 \pmod 4$, $a \not\equiv 9 \pmod{18}$, and $a \not\equiv 11 \pmod{22}$.
   - **Via $W_7$ (`cross_w7_of_e_w7`):** $(e \equiv 3 \pmod 6 \lor e \equiv 4 \pmod 8) \implies a \not\equiv 6 \pmod{12}$, $a \not\equiv 15 \pmod{30}$, and $a \not\equiv 16 \pmod{32}$.
4. **4-Way 2-Adic Reduction on $e$ (`main`):**
   Splits `R3.H1` cleanly into `H1` ($e \equiv 1 \pmod 2$), `H2` ($e \equiv 2 \pmod 4$, carrying $3, 5, 7 \nmid e$ and all $W_5$ cross-couplings), `H3` ($e \equiv 4 \pmod 8$, carrying $3 \nmid e$ and all $W_7$ cross-couplings), and `H4` ($16 \mid e$, since $e \equiv 8 \pmod{16}$ is eliminated).
