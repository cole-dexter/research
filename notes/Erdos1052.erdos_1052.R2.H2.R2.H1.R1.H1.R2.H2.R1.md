# Research Note: `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H2.R1`

**Co-Authors & Owners:** Cole Dexter, Gemini 4 Neon  
**Parent Step:** `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H2` (pure $S$-escaping shift children of seed prime pairs in fixed-core unitary perfect completions)  
**Artifact Type:** Substantive 3-way Lean 4 reduction (`H1 → H2 → H3 → target`)  
**Branch:** `cole-dexter/open-math-agents` → `oma/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H2.R1`  
**Mirrored Proof File:** `proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H2.R1.lean`  
**Verification Verdict:** `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`

---

## Context

Erdős Problem #1052 asks whether there are only finitely many unitary perfect numbers ($n = \sum_{d \mid n, \gcd(d, n/d)=1, d < n} d$). Under the fixed-core reduction tree (`R2.H2.R2.H1.R1.H1.R2`), bounding all exponents $a \ge 5$ for a fixed odd powerful core $c$ reduces to bounding $\min(p, r) \le B(c)$ for distinct support primes $p, r \in S$ dividing the seed $2^a + 1$ whose odd shift-children $d_p = \operatorname{ordCompl}_2(1+p) > 1$ and $d_r = \operatorname{ordCompl}_2(1+r) > 1$ are coprime to $c$, squarefree, pairwise coprime, coprime to $2^a + 1$, and divide $\prod_{q \in (S \setminus \{p\}) \setminus \{r\}} q$.

Both known non-trivial examples in this regime ($87360 = 2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$ with $(p,r)=(5,13)$, and Wall's fifth unitary perfect number $2^{18} \cdot 5^4 \cdot 3 \cdot 7 \cdot 11 \cdot 13 \cdot 19 \cdot 37 \cdot 79 \cdot 109 \cdot 157 \cdot 313$ with $(p,r)=(13,37)$) lie in the singly-even exponent regime $a \equiv 2 \pmod 4$.

---

## Unconditionally Proved Theorems

All theorems below are formally proved in Lean 4 with zero `sorry`s and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact $2$-adic order rigidity (`two_pow_succ_val_dvd_pred_of_dvd_two_pow_add_one`, `even_seed_prime_shift_props`)**:
   For any odd prime $p \mid 2^a + 1$ with $a > 0$, letting $t = v_2(a) = a.\mathrm{factorization}\ 2$:
   $$2^{t+1} \mid p - 1.$$
   Whenever $2 \mid a$ ($t \ge 1$), this forces $p \equiv 1 \pmod 4$, exact halving
   $$1 + p = 2 \cdot \operatorname{ordCompl}_2(1 + p),$$
   and higher $2$-adic congruence for the shift child:
   $$2^t \mid \operatorname{ordCompl}_2(1 + p) - 1.$$

2. **Odd-exponent quadratic reciprocity and mod-$24$ restriction (`odd_seed_prime_mod_eight`, `odd_seed_prime_mod_twentyfour`)**:
   When $a$ is odd, $-2$ is a quadratic residue modulo every odd prime $p \mid 2^a + 1$, forcing $p \equiv 1 \text{ or } 3 \pmod 8$ and $v_2(1 + p) \le 2$, i.e.
   $$1 + p \in \{2 \cdot \operatorname{ordCompl}_2(1 + p), \; 4 \cdot \operatorname{ordCompl}_2(1 + p)\}.$$
   Combined with $3 \mid 2^a + 1$ and $\gcd(\operatorname{ordCompl}_2(1+p), 2^a + 1) = 1$, this forces $p \equiv 1 \pmod 3$, hence
   $$p \equiv 1 \text{ or } 19 \pmod{24}.$$

3. **Singly-even mod-$5$ exclusion (`singly_even_mod_five_exclusion`)**:
   When $a \equiv 2 \pmod 4$, $5 \mid 2^a + 1$, so seed-coprimality of $\operatorname{ordCompl}_2(1 + p)$ forces $p \not\equiv 4 \pmod 5$ alongside $p \equiv 1 \pmod 4$ and $1 + p = 2 \cdot \operatorname{ordCompl}_2(1 + p)$.

4. **Doubly-even Mersenne-child obstructions and depth-2 cascade (`even_card_primeFactors_of_all_mersenne_of_four_dvd`, `prime_child_cascade_of_four_dvd`, `three_not_dvd_all_mersenne_of_eight_dvd`, `coprime_shift_fermat_factor`)**:
   When $4 \mid a$ ($t \ge 2$), $d_p = \operatorname{ordCompl}_2(1+p) \equiv 1 \pmod{2^t}$, so $d_p \equiv 1 \pmod 4$ and $\gcd(1 + p, 2^{2^t} + 1) = 1$. Consequently:
   - If every prime factor of $d_p$ is a Mersenne prime ($\prod_{q \in d_p.\mathrm{primeFactors}} \operatorname{ordCompl}_2(1 + q) = 1$), then $\omega(d_p)$ **must be even** (in particular $d_p$ is composite, never a Mersenne prime).
   - If $d_p$ is prime, then $d_p$ must cascade to a non-trivial grandchild: $1 + d_p = 2 \cdot \operatorname{ordCompl}_2(1 + d_p)$, $\operatorname{ordCompl}_2(1 + d_p) > 1$, and $2^{t-1} \mid \operatorname{ordCompl}_2(1 + d_p) - 1$.
   - When $8 \mid a$ and $3 \mid d_p$, $d_p$ cannot be a product of Mersenne primes at all (via a $\mathbb{Z}/8\mathbb{Z}$ obstruction).

5. **Depth-2 residual divisibility, unique support parents, and fixed-core hit budget (`residual_depth_two_divisibility`, `unique_support_parent`, `core_hit_card_le`)**:
   - Cancelling $p \cdot r \cdot d_p \cdot d_r$ from `seed_divisibility` yields the exact residual divisibility
     $$\frac{2^a + 1}{p r} \cdot \prod_{q \in (S \setminus \{p\}) \setminus \{r\}} \operatorname{ordCompl}_2(1 + q) \;\Big|\; c \cdot \prod_{q \in ((S \setminus \{p\}) \setminus \{r\}) \setminus (d_p d_r).\mathrm{primeFactors}} q.$$
   - Every prime $q \in S$ divides $1 + x$ for at most one $x \in S$.
   - In any fixed-core completion $S$ of $2^a c$, the number of core-hitting support primes satisfies
     $$|\{q \in S : \neg \operatorname{Coprime}(1 + q, c)\}| \le \Omega(c) = \sum_{\ell \in c.\mathrm{primeFactors}} v_\ell(c).$$

---

## Subgoal Split

The reduction `main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2` splits the target cleanly into the three canonical Graham $2$-adic regimes:
- **`H1` (`Odd a`)**: equipped with $p, r \equiv 1, 19 \pmod{24}$, $1+p \in \{2 d_p, 4 d_p\}$, $1+r \in \{2 d_r, 4 d_r\}$, and depth-2 residual divisibility.
- **`H2` (`a % 4 = 2`)**: equipped with $p, r \equiv 1 \pmod 4$, $p, r \not\equiv 4 \pmod 5$, exact halving $1+p = 2 d_p$, $1+r = 2 d_r$, and depth-2 residual divisibility.
- **`H3` (`4 ∣ a`)**: equipped with $2^{v_2(a)+1} \mid p-1, r-1$, exact halving, $2^{v_2(a)} \mid d_p-1, d_r-1$, Fermat-factor coprimality $\gcd(1+p, 2^{2^{v_2(a)}}+1) = 1$, the all-Mersenne even-$\omega$ obstruction on $d_p$ and $d_r$, and depth-2 residual divisibility.
