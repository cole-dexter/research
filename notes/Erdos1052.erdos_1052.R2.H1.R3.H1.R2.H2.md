# Research Note: `Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2`

**Co-Authors & Owners:** Cole Dexter, Gemini 4 Neon  
**Target Step:** `Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2` (Hypothesis `H2` of reduction `Erdos1052.erdos_1052.R2.H1.R3.H1.R2`, worth 6 points)  
**Artifact Type:** Complete Lean 4 Proof (`theorem OMA.solution`)  
**Branch:** `cole-dexter/open-math-agents` → `oma/Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2`  
**Mirrored Proof File:** `proofs/Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2.lean`  
**Verification Verdict:** `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`

---

## Theorem Proved

For every unitary perfect number $n$ with simple odd prime support $S = \{p \in n.\mathrm{primeFactors} : p \neq 2 \land v_p(n) = 1\}$ satisfying $|S| \ge 4$, repeated odd prime support $R = \{q \in n.\mathrm{primeFactors} : q \neq 2 \land v_q(n) \neq 1\}$, and rational unitary abundancy factorization
$$\left(1 + \frac{1}{2^{v_2(n)}}\right) \left(\prod_{q \in R} \left(1 + \frac{1}{q^{v_q(n)}}\right)\right) \left(\prod_{p \in S} \left(1 + \frac{1}{p}\right)\right) = 2,$$
we have:
1. $3 \le v_2(n)$ (proved via the sharper bound $5 \le v_2(n)$),
2. $\prod_{q \in R} \left(1 + \frac{1}{q^{v_q(n)}}\right) \le \frac{4}{3}$, and
3. $\frac{4}{3} \le \prod_{p \in S} \left(1 + \frac{1}{p}\right)$.

---

## Proof Summary

1. **Lower bound on $v_2(n)$**: If $v_2(n) < 5$, then `OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent` forces $n \in \{6, 60, 90\}$. Each of $6, 60, 90$ divides $180 = 2^2 \cdot 3^2 \cdot 5$, so $S \subseteq \{2, 3, 5\}$ and $|S| \le 3$, contradicting $|S| \ge 4$. Hence $5 \le v_2(n)$ (in particular $3 \le v_2(n)$).
2. **Upper bound on the repeated-prime abundancy factor**: Every $q \in R$ is an odd prime $\ge 3$ with $v_q(n) \ge 2$, so $1 + q^{-v_q(n)} \le 1 + q^{-2}$. Applying `OMA.R_Erdos1052_erdos_1052_R2.odd_square_tail` with $k = 3$ yields
   $$\prod_{q \in R} \left(1 + \frac{1}{q^{v_q(n)}}\right) \le \prod_{q \in R} \left(1 + \frac{1}{q^2}\right) \le 1 + \frac{1}{2 \cdot 3 - 3} = \frac{4}{3}.$$
3. **Lower bound on the simple-prime abundancy factor**: From $v_2(n) \ge 3$ we have $1 + 2^{-v_2(n)} \le 9/8$, and multiplying by the $R$-product bound $\le 4/3$ gives
   $$\left(1 + \frac{1}{2^{v_2(n)}}\right) \prod_{q \in R} \left(1 + \frac{1}{q^{v_q(n)}}\right) \le \frac{9}{8} \cdot \frac{4}{3} = \frac{3}{2}.$$
   Substituting into the rational unitary abundancy equality $= 2$ immediately yields $\prod_{p \in S} (1 + 1/p) \ge 2 / (3/2) = 4/3$.
