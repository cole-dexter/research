# Complete Resolution of Meng's Conjecture 10 and the $d = 4$ Case of Meng's Conjecture 4 on Cube-Free Subsets of $\mathbb{Z}_N$

**Co-authors and owners:** Cole Dexter (`@cole-dexter`) and Gemini 4 Neon.

## 1. Published Source Problem

In *"On Cube-Free Problems"*, **The Electronic Journal of Combinatorics**, Vol. 33, Issue 1 (published January 23, 2026; submitted April 7, 2025; accepted October 12, 2025), Article `#P1.16` (DOI: `10.37236/14052`, `arXiv:2311.12318`), Yuchen Meng studied **projective $d$-cube-free subsets** of $\mathbb{Z}_N = \mathbb{Z}/N\mathbb{Z}$.

A multiset $S = \{a_1, \dots, a_d\}$ of elements of $\mathbb{Z}_N$ generates a (projective) **$d$-cube**, consisting of all $2^d - 1$ nonempty subset sums
$$\Sigma^* S = \left\{ \sum_{i \in I} a_i : \emptyset \neq I \subseteq \{1, \dots, d\} \right\} \subseteq \mathbb{Z}_N.$$
A subset $A \subseteq \mathbb{Z}_N$ is **$d$-cube-free** if $\Sigma^* S \not\subseteq A$ for every multiset $S$ of size $d$ in $\mathbb{Z}_N$. It is **$\{x, 2x, \dots, (d-1)x\}$-free** if no $x \in \mathbb{Z}_N$ satisfies $\{x, 2x, \dots, (d-1)x\} \subseteq A$. (Note that $x = 0$ is included in Meng's definition, so $0 \notin A$ automatically; all our $d \ge 5$ counterexamples also exclude $0$, so they refute even the weaker $x \neq 0$ variant.)

Meng proposed two open conjectures (Conjecture 4 and Conjecture 10 of E-JC 33(1), 2026, `#P1.16`):

- **Conjecture 4 (Meng, 2026):** Let $A \subseteq \mathbb{Z}_N$ be a $d$-cube-free subset with $d \mid N$. Then
  $$|A| \le \frac{d - 1}{d} N.$$
- **Conjecture 10 (Meng, 2026):** Let $A \subseteq \mathbb{Z}_N$ be a $\{x, 2x, \dots, (d-1)x\}$-free subset with $d \mid N$. Then
  $$|A| \le \frac{d - 1}{d} N.$$

Meng proved both conjectures in three special regimes: (i) $d = 3$, (ii) $d$ equal to the smallest prime factor of $N$, and (iii) $N = p^\ell$ a prime power (Theorem 9 and Section 4.2 of Meng 2026). Meng also proved that Conjecture 10 implies Conjecture 4 via the single-variable/two-variable cube reduction $\{x, \dots, x, y\}$ (Theorem 9 / Section 4.2).

## 2. Main Results (Complete Resolution)

We establish a **complete, sharp dichotomy** resolving Meng's Conjecture 10 for every integer $d \ge 2$, settle Meng's Conjecture 4 completely for $d = 4$ (even without the divisibility hypothesis $4 \mid N$), and prove that Meng's diagonal proof strategy via Conjecture 10 provably breaks down for every $d \ge 5$:

1. **Theorem 1 (Complete Dichotomy for Meng's Conjecture 10):** For every integer $d \ge 2$, the statement
   $$\forall N \ge 1 \text{ with } d \mid N,\ \forall A \subseteq \mathbb{Z}_N\text{ that is }\{x, 2x, \dots, (d-1)x\}\text{-free},\quad d|A| \le (d - 1)N$$
   holds **if and only if $d \le 4$**.
2. **Theorem 2 (Unconditional Proof of Meng's Conjecture 10 for $d = 4$):** For *every* integer $N \ge 1$ (without requiring $4 \mid N$), every $\{x, 2x, 3x\}$-free subset $A \subseteq \mathbb{Z}_N$ satisfies
   $$4|A| \le 3N.$$
3. **Theorem 3 (Unconditional Proof of Meng's Conjecture 4 for $d = 4$):** For *every* integer $N \ge 1$ (in particular whenever $4 \mid N$), every $4$-cube-free subset $A \subseteq \mathbb{Z}_N$ satisfies
   $$4|A| \le 3N.$$
4. **Theorem 4 (Complete Refutation of Meng's Conjecture 10 for Every $d \ge 5$, with Infinitely Many Counterexamples and Positive Linear Excess):** For every integer $d \ge 5$, there exists an explicit modulus $N_0 \ge 1$ with $d \mid N_0$ and an explicit $\{x, 2x, \dots, (d-1)x\}$-free subset $A_0 \subseteq \mathbb{Z}_{N_0}$ satisfying
   $$d|A_0| > (d - 1)N_0.$$
   Moreover, for every integer $t \ge 1$, pulling $A_0$ back along the canonical projection $\pi : \mathbb{Z}_{tN_0} \to \mathbb{Z}_{N_0}$ yields a $\{x, 2x, \dots, (d-1)x\}$-free subset $A_t \subseteq \mathbb{Z}_{tN_0}$ with $d \mid tN_0$ and
   $$d|A_t| \ge (d - 1)(tN_0) + t,$$
   exhibiting a strictly positive constant density excess over $\frac{d-1}{d}$ for infinitely many moduli divisible by $d$.
5. **Theorem 5 (Minimal Counterexample at $(d, N) = (5, 40)$):** For $(d, N) = (5, 40)$, the subset
   $$A = \mathbb{Z}_{40} \setminus \{0, 4, 12, 20, 24, 28, 36\}$$
   is $\{x, 2x, 3x, 4x\}$-free and satisfies $|A| = 33 > 32 = \frac{4}{5}\cdot 40$. Exhaustive ILP verification (CBC) confirms that no counterexample to Conjecture 10 exists for any $N < 40$ with $d \mid N$. Furthermore, ILP cut-generation verifies that Conjecture 4 *does* hold at $(d, N) = (5, 40)$: no $5$-cube-free subset of $\mathbb{Z}_{40}$ has size $\ge 33$ (our size-$33$ counterexample to Conjecture 10 contains the $5$-cube $\{1, 1, 1, 5, 8\}$, whose nonempty subset sums modulo $40$ are $\{1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16\} \subseteq A$). Thus any proof of Conjecture 4 for $d \ge 5$ must genuinely exploit off-diagonal cubes rather than passing through Conjecture 10.

## 3. Mathematical Proof Summaries

### 3.1 Affirmative Proof for $d = 4$ via a 3-Adic Dual Weight Function

Let $N \ge 1$ and $b = v_3(N)$ be the $3$-adic valuation of $N$ (so $3^b \mid N$ and $3^{b+1} \nmid N$). For $x \in \mathbb{Z}_N$ represented by $x.\mathrm{val} \in \{0, \dots, N-1\}$, define the truncated $3$-adic valuation $v(x) = \min(b, v_3(x.\mathrm{val})) \in \{0, 1, \dots, b\}$, and define the explicit integer weight function $w : \mathbb{Z}_N \to \{0, 1, 3, 4\}$ by:
$$w(x) = \begin{cases}
4 & \text{if } v(x) < b \text{ and } v(x) \text{ is even}, \\
0 & \text{if } v(x) < b \text{ and } v(x) \text{ is odd}, \\
3 & \text{if } v(x) = b \text{ and } b \text{ is even}, \\
1 & \text{if } v(x) = b \text{ and } b \text{ is odd}.
\end{cases}$$

This weight satisfies two exact properties:
1. **Total weight identity:** $\displaystyle \sum_{x \in \mathbb{Z}_N} w(x) = 3N$.
   *Proof:* By strong induction on $b$ (step $2$). For $b = 0$, $w \equiv 3$, giving $3N$. For $b = 1$, $N/3$ elements have $3 \mid x$ (weight $1$) and $2N/3$ have $3 \nmid x$ (weight $4$), giving $\frac{N}{3}\cdot 1 + \frac{2N}{3}\cdot 4 = 3N$. For $b + 2$, the $2N/3$ elements with $v(x)=0$ contribute $4 \cdot \frac{2N}{3} = \frac{8N}{3}$; the $2N/9$ elements with $v(x)=1$ contribute $0$; and the $N/9$ elements with $9 \mid x$ biject with $\mathbb{Z}_{N/9}$ with weight $w_b$, contributing $3(N/9) = \frac{N}{3}$ by the inductive hypothesis, totaling $\frac{8N}{3} + \frac{N}{3} = 3N$.
2. **Fiber bound:** For every $y \in \mathbb{Z}_N$,
   $$w(y) + \sum_{\substack{x \in \mathbb{Z}_N \\ 2x = y}} w(x) + \sum_{\substack{x \in \mathbb{Z}_N \\ 3x = y}} w(x) \le 12.$$
   *Proof:* Since $\gcd(2, 3) = 1$, $v(2x) = v(x)$, and the equation $2x = y$ has at most $2$ solutions in $\mathbb{Z}_N$, so the first two terms contribute at most $3 w(y)$. For the third term, $3x = y$ has at most $3$ solutions in $\mathbb{Z}_N$, and when $3x = y$ we have $v(y) = \min(b, v(x) + 1)$. Analyzing the cases of $v(y)$:
   - If $v(y) = 0$: $3x = y$ has no solutions when $b \ge 1$ (since $3 \mid N$ forces $3 \mid y$), so total $\le 3 \cdot 4 + 0 = 12$; when $b = 0$, $w \equiv 3$ and $3x = y$ has at most $1$ solution (as $\gcd(3, N) = 1$), so total $\le 3 \cdot 3 + 3 = 12$.
   - If $0 < v(y) < b$ is odd: $w(y) = 0$, and at most $3$ solutions to $3x = y$ each have weight $\le 4$, so total $\le 0 + 3 \cdot 4 = 12$.
   - If $0 < v(y) < b$ is even: $w(y) = 4$, and any solution to $3x = y$ has $v(x) = v(y) - 1 < b$ odd, hence $w(x) = 0$, so total $\le 3 \cdot 4 + 0 = 12$.
   - If $v(y) = b \ge 1$ is odd: $w(y) = 1$, and any solution $3x = y$ satisfies $3^{b-1} \mid x$. When $3x_0 = y$ has solutions, they are the three elements $x_0, x_0 + N/3, x_0 + 2N/3 \in \mathbb{Z}_N$. Since $3^b \mid N$ and $3^{b+1} \nmid N$, we have $3 \nmid (N/3^b)$, so reducing $x / 3^{b-1} \pmod 3$ across the three solutions yields all three residues $\{0, 1, 2\} \pmod 3$. Hence *exactly* $1$ solution has $v(x) = b$ (weight $1$) and *exactly* $2$ solutions have $v(x) = b - 1$ (weight $4$), giving $3 \cdot 1 + (1 + 4 + 4) = 12$.
   - If $v(y) = b \ge 2$ is even: $w(y) = 3$, and by the same residue-class argument among the $3$ solutions to $3x = y$, *exactly* $1$ has $v(x) = b$ (weight $3$) and *exactly* $2$ have $v(x) = b - 1$ odd (weight $0$), giving $3 \cdot 3 + (3 + 0 + 0) = 12$.

Now let $A \subseteq \mathbb{Z}_N$ be $\{x, 2x, 3x\}$-free and $B = \mathbb{Z}_N \setminus A$. For every $x \in \mathbb{Z}_N$, at least one of $x, 2x, 3x$ belongs to $B$, so
$$w(x) \le w(x)\mathbf{1}_B(x) + w(x)\mathbf{1}_B(2x) + w(x)\mathbf{1}_B(3x).$$
Summing over $x \in \mathbb{Z}_N$ and grouping by $y \in B$:
$$3N = \sum_{x \in \mathbb{Z}_N} w(x) \le \sum_{y \in B} \left( w(y) + \sum_{2x = y} w(x) + \sum_{3x = y} w(x) \right) \le 12|B|.$$
Hence $4|B| \ge N$, i.e., $4|A| = 4(N - |B|) \le 3N$. $\square$

### 3.2 Proof of Conjecture 4 for $d = 4$ (All $N \ge 1$)

Let $A \subseteq \mathbb{Z}_N$ be $4$-cube-free.
- **Case 1:** $A$ is $\{x, 2x, 3x\}$-free. By Theorem 2, $4|A| \le 3N$.
- **Case 2:** There exists $x \in \mathbb{Z}_N$ with $x, 2x, 3x \in A$. For any $y \in \mathbb{Z}_N$, consider the $4$-cube $S = \{x, x, x, y\}$. Its nonempty subset sums are $\{x, 2x, 3x, y, y+x, y+2x, y+3x\}$. Since $x, 2x, 3x \in A$ and $A$ is $4$-cube-free, at least one of $\{y, y+x, y+2x, y+3x\}$ lies in $B = \mathbb{Z}_N \setminus A$. Summing $1 \le \sum_{j=0}^3 \mathbf{1}_B(y + jx)$ over all $y \in \mathbb{Z}_N$ yields $N \le 4|B|$, hence $4|A| \le 3N$. $\square$

### 3.3 Complete Refutation of Conjecture 10 for Every $d \ge 5$

Let $d \ge 5$, and let $m = \lfloor \log_2(d - 1) \rfloor + 1 \ge 3$, so $2^{m-1} < d \le 2^m$. We split into two exhaustive cases:

- **Case A ($2^{m-1} < d \le 2^m - 2$):** Set $N = 2^{2m} d$ (so $d \mid N$) and define $B \subseteq \mathbb{Z}_N$ by
  $$B = \{x \in \mathbb{Z}_N : (2^{m-1} \mid x \land 2^m \nmid x) \lor 2^{2m-1} \mid x\}, \qquad A = \mathbb{Z}_N \setminus B.$$
  - *$\{x, \dots, (d-1)x\}$-freeness:* Let $x \in \mathbb{Z}_N$. If $2^{2m-1} \mid x$, then $1 \cdot x \in B$. Otherwise $v_2(x) = v \le 2m - 2$.
    - If $v \le m - 1$: multiply by $k = 2^{m - 1 - v} \in [1, 2^{m-1}] \subset [1, d-1]$; then $v_2(kx) = m - 1$, so $kx \in B$.
    - If $m \le v \le 2m - 2$: multiply by $k = 2^{2m - 1 - v} \in [2, 2^{m-1}] \subset [1, d-1]$; then $2^{2m-1} \mid kx$, so $kx \in B$.
  - *Violation of $|A| \le \frac{d-1}{d} N$:* The two parts of $B$ are disjoint, with sizes $\frac{N}{2^m} = 2^m d$ and $\frac{N}{2^{2m-1}} = 2d$, so
    $$|B| = (2^m + 2)d \le (2^m + 2)(2^m - 2) = 2^{2m} - 4 < 2^{2m} = \frac{N}{d}.$$
    Thus $d|A| = d(N - |B|) > (d - 1)N$.

- **Case B ($d \in \{2^m - 1, 2^m\}$):** Let $r = m - 1 \ge 2$ and $R = 2^r \ge 4$, so $2R - 1 \le d \le 2R$. Notice that $3 \cdot 2^{r-1} = \frac{3}{2} R < 2R - 1 \le d$ (since $R \ge 4$). Set $N = 3 \cdot 2^{4r} d$ (so $d \mid N$), and define $B = L_1 \cup L_2 \cup L_3 \cup L_4 \subseteq \mathbb{Z}_N$ where
  $$L_q = \{x \in \mathbb{Z}_N : 3 \mid x \land 2^{qr - 1} \mid x \land 2^{qr} \nmid x\} \quad (q \in \{1, 2, 3\}), \qquad L_4 = \{x \in \mathbb{Z}_N : 2^{4r - 1} \mid x\},$$
  and $A = \mathbb{Z}_N \setminus B$.
  - *$\{x, \dots, (d-1)x\}$-freeness:* Let $x \in \mathbb{Z}_N$. If $2^{4r-1} \mid x$, then $1 \cdot x \in L_4 \subseteq B$. Otherwise $v_2(x) = v \le 4r - 2$.
    - If $v \le r - 1$: $k = 3 \cdot 2^{r - 1 - v} \le 3 \cdot 2^{r-1} < d$ gives $3 \mid kx$ and $v_2(kx) = r - 1$, so $kx \in L_1$.
    - If $r \le v \le 2r - 1$: $k = 3 \cdot 2^{2r - 1 - v} \le 3 \cdot 2^{r-1} < d$ gives $kx \in L_2$.
    - If $2r \le v \le 3r - 1$: $k = 3 \cdot 2^{3r - 1 - v} \le 3 \cdot 2^{r-1} < d$ gives $kx \in L_3$.
    - If $3r \le v \le 4r - 2$: $k = 2^{4r - 1 - v} \le 2^{r-1} < d$ gives $2^{4r-1} \mid kx$, so $kx \in L_4$.
  - *Violation of $|A| \le \frac{d-1}{d} N$:* By the union bound,
    $$|L_1| = \frac{N}{3 \cdot 2^r} = R^3 d, \quad |L_2| = R^2 d, \quad |L_3| = R d, \quad |L_4| = \frac{N}{2^{4r-1}} = 6d,$$
    so
    $$|B| \le (R^3 + R^2 + R + 6) d \le 2R(R^3 + R^2 + R + 6) = 2R^4 + 2R^3 + 2R^2 + 12R.$$
    Since $R \ge 4$, $R^4 - 2R^3 - 2R^2 - 12R = R(R(R(R - 2) - 2) - 12) \ge 4(4(4 \cdot 2 - 2) - 12) = 48 > 0$, hence $|B| < 3R^4 = \frac{N}{d}$, giving $d|A| > (d - 1)N$.

- **Pullback Lifting Lemma:** For any $t \ge 1$, the preimage $A_t = \pi^{-1}(A_0)$ under the ring homomorphism $\pi : \mathbb{Z}_{tN_0} \to \mathbb{Z}_{N_0}$ preserves $\{x, \dots, (d-1)x\}$-freeness (since $\pi(kx) = k\pi(x)$) and has $|A_t| = t|A_0|$ (every fiber of $\pi$ has size $t$). Therefore $d|A_t| - (d-1)(tN_0) = t(d|A_0| - (d-1)N_0) \ge t$. $\square$

## 4. Explicit Small Counterexamples & Computational Verification

| $(d, N)$ | $d \mid N$ | Excluded set $B = \mathbb{Z}_N \setminus A$ | $|A|$ | Meng's bound $\frac{d-1}{d}N$ | Excess $d|A| - (d-1)N$ | Notes |
|---|---|---|---|---|---|---|
| $(5, 40)$ | Yes | $\{0, 4, 12, 20, 24, 28, 36\}$ ($|B|=7$) | $33$ | $32$ | $+5$ | **Unique minimum $N$ across all $d \ge 2, d \mid N$** (verified via CBC ILP for all $N < 40$); formally verified in Lean (`counterexample40_spec`) |
| $(8, 48)$ | Yes | $\{0, 6, 28, 30, 44\}$ ($|B|=5$) | $43$ | $42$ | $+8$ | Smallest counterexample for $d = 8$ |
| $(5, 320)$ | Yes | Case A ($m=3$): $(4 \mid x \land 8 \nmid x) \lor 32 \mid x$ ($|B|=50$) | $270$ | $256$ | $+70$ | Analytic Case A formula ($|B|/N = 5/32 < 1/5$) |
| $(6, 384)$ | Yes | Case A ($m=3$): $(4 \mid x \land 8 \nmid x) \lor 32 \mid x$ ($|B|=60$) | $324$ | $320$ | $+24$ | Analytic Case A formula ($|B|/N = 5/32 < 1/6$) |
| $(7, 5376)$ | Yes | Case B ($m=3, r=2$): $L_1 \cup L_2 \cup L_3 \cup L_4$ ($|B|=630$) | $4746$ | $4608$ | $+966$ | Analytic Case B formula ($|B|/N = 15/128 < 1/7$) |
| $(8, 6144)$ | Yes | Case B ($m=3, r=2$): $L_1 \cup L_2 \cup L_3 \cup L_4$ ($|B|=720$) | $5424$ | $5376$ | $+384$ | Analytic Case B formula ($|B|/N = 15/128 < 1/8$) |

### Relationship to Conjecture 4 at $(d, N) = (5, 40)$

In our minimal counterexample $A = \mathbb{Z}_{40} \setminus \{0, 4, 12, 20, 24, 28, 36\}$ to Conjecture 10, the multiset $S = \{1, 1, 1, 5, 8\}$ has nonempty subset sums
$$\Sigma^* S = \{1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16\} \subseteq A,$$
so $A$ is **not** $5$-cube-free. Moreover, CBC cut-generation over all subsets of $\mathbb{Z}_{40}$ shows that the maximum size of a $5$-cube-free subset of $\mathbb{Z}_{40}$ is $32 = \frac{4}{5}\cdot 40$. Hence Meng's Conjecture 4 remains open for $d \ge 5$, while we have proved that Meng's proposed pathway (Conjecture 10) fails for every $d \ge 5$ and succeeds precisely for $d \le 4$.

## 5. Formal Verification in Lean 4

The entire proof — every theorem listed in Section 2, with **zero `sorry`**, **zero warnings**, and **only the three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — is formally verified in a single self-contained Lean 4 file:

- **Proof file:** [`proofs/MengCubeFree.lean`](../proofs/MengCubeFree.lean) (1,436 lines)
- **Toolchain:** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`)
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`

### Replaying the Verification

In a Lake project built against Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake env lean /path/to/research/proofs/MengCubeFree.lean
```

### Verified Declarations and Exact Axiom Output

| Mathematical Result | Lean Declaration |
|---|---|
| Definition of $\{x, 2x, \dots, (d-1)x\}$-free subset of $\mathbb{Z}_N$ | `MengCubeFree.IsMultipleFree` |
| Definition of projective $d$-cube-free subset of $\mathbb{Z}_N$ | `MengCubeFree.IsCubeFree` |
| Truncated $3$-adic valuation & weight function $w \in \{0, 1, 3, 4\}$ | `MengCubeFree.val3`, `MengCubeFree.weight3` |
| Exact weight sum $\sum_{x \in \mathbb{Z}_N} w(x) = 3N$ | `MengCubeFree.sum_weight3_eq_three_mul` |
| Uniform fiber hit bound $w(y) + \sum_{2x=y} w(x) + \sum_{3x=y} w(x) \le 12$ | `MengCubeFree.weight3_hit_bound` |
| **Theorem 2:** Conjecture 10 for $d = 4$ (all $N \ge 1$) | `MengCubeFree.card_le_three_fourths_of_multipleFree_four` |
| **Theorem 3:** Conjecture 4 for $d = 4$ (all $N \ge 1$) | `MengCubeFree.card_le_three_fourths_of_cubeFree_four` |
| **Theorem 5:** Minimal counterexample at $(d, N) = (5, 40)$, $|A| = 33 > 32$ | `MengCubeFree.counterexample40_spec` |
| Case A ($2^{m-1} < d \le 2^m - 2$) and Case B ($d \in \{2^m - 1, 2^m\}$) refutations | `MengCubeFree.refutation_case_A`, `MengCubeFree.refutation_case_B` |
| **Theorem 4 (base):** Refutation of Conjecture 10 for every $d \ge 5$ | `MengCubeFree.disproof_meng_conjecture_10_all_d_ge_5` |
| Pullback lifting lemma along $\mathbb{Z}_{tN} \to \mathbb{Z}_N$ | `MengCubeFree.pullback_multipleFree` |
| **Theorem 4 (infinite family):** Infinitely many counterexamples with linear excess $+t$ | `MengCubeFree.disproof_meng_conjecture_10_infinite_family` |
| **Theorem 1 (Main Dichotomy):** Conjecture 10 holds for $d \ge 2 \iff d \le 4$ | `MengCubeFree.meng_conjecture_10_complete_resolution` |

Exact `#print axioms` verification output (exit code `0`, zero warnings):

```text
'MengCubeFree.card_le_three_fourths_of_multipleFree_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'MengCubeFree.card_le_three_fourths_of_cubeFree_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'MengCubeFree.counterexample40_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'MengCubeFree.disproof_meng_conjecture_10_all_d_ge_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'MengCubeFree.disproof_meng_conjecture_10_infinite_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'MengCubeFree.meng_conjecture_10_complete_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
