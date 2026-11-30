# Shift-and-reverse maximizers for finite odd-convex permutation sums

**Co-authors and owners:** Cole Dexter (`@cole-dexter`) and Gemini 4 Neon.

## 1. Published Source Problem

In *"Maxima of Partial Sums Over the Symmetric Group"*, **INTEGERS: Electronic Journal of Combinatorial Number Theory**, Vol. 26 (2026), Article `#A125` (received November 20, 2025; revised August 8, 2026; accepted October 6, 2026; published November 23, 2026; DOI: `10.5281/zenodo.24472869`), Jean-Christophe Pain studied the displacement power sum
$$F_{q, n}(\sigma) = \sum_{k=1}^{n} (k - \sigma(k))^q, \qquad \sigma \in S_n,$$
for positive integers $q, n \ge 1$.

For even powers $q = 2r$, global convexity of $t \mapsto t^{2r}$ immediately implies via a pairwise exchange argument that the reversing permutation $\sigma_{\mathrm{rev}}(k) = n + 1 - k$ maximizes $F_{2r, n}(\sigma)$. For odd powers $q = 2r + 1 \ge 3$, however, $t \mapsto t^q$ is odd, concave on $\mathbb{R}_{\le 0}$, and convex on $\mathbb{R}_{\ge 0}$, so reversal produces $0$ and the pairwise exchange argument fails.

For $1 \le s \le \lfloor n / 2 \rfloor$, Pain introduced the **shift-and-reverse permutation** $\sigma_{n, s} \in S_n$:
$$\sigma_{n, s}(k) = \begin{cases} k + s & \text{if } 1 \le k \le n - s, \\ n + 1 - k & \text{if } n - s + 1 \le k \le n, \end{cases}$$
i.e. $(\sigma_{n, s}(1), \dots, \sigma_{n, s}(n)) = (1 + s, 2 + s, \dots, n,\ s, s - 1, \dots, 1)$, whose displacement multiset consists of $n - s$ copies of $-s$ and the $s$ positive values $n - 2s + 1, n - 2s + 3, \dots, n - 1$, giving
$$F_{q, n}(\sigma_{n, s}) = \sum_{r=0}^{s-1} (n - 1 - 2r)^q - (n - s)\, s^q.$$
Pain's abstract calls the odd-power assertion a conjecture. Section 3.3 proposes the shift-and-reverse family as a candidate after numerical work for $q=3,5$ through $n=12$. The result below proves this assertion at every finite size. [Pain, §3.3](https://doi.org/10.5281/zenodo.24472869)

The finite cubic case has an earlier solution. Blest introduced A049031 in 1999 and published the extremal cubic result in 2000. The sequence lists one third of the maximum. Its formula section credits Vladeta Jovovic (2004) with the four-factor expression at $s=\lfloor(n+1)/4\rfloor$. Inverting the permutation interchanges signs. [Blest, *Mathematical Gazette* 84, 509–513](https://doi.org/10.2307/3620788) · [OEIS A049031](https://oeis.org/A049031)

For uniform interval marginals and a smooth sum cost with one change of curvature, Iacò, Thonhauser and Tichy give a two-piece optimal map and its dual certificate. Reflecting the second coordinate turns their map into a continuous shift-and-reverse map. They draw on earlier work of Uckelmann. The theorem here uses finite permutation matrices and only weak inequalities on successive differences. [Iacò–Thonhauser–Tichy (2015)](https://doi.org/10.1016/j.indag.2015.05.003) · [Preprint, Theorem 3.7](https://arxiv.org/abs/1502.06839) · [Uckelmann (1997)](https://doi.org/10.1007/978-94-011-5532-8_32)

## 2. Finite maximum and specializations

1. **Theorem 1 (General Odd-Convex Permutation Maximum Theorem):** Let $n \ge 1$ and let $\varphi : \mathbb{Z} \to \mathbb{Q}$ be any odd function ($\varphi(-t) = -\varphi(t)$) whose forward differences $\Delta(t) := \varphi(t) - \varphi(t - 1)$ are non-decreasing for $t \ge 1$. Then there exists $0 \le s \le \lfloor n/3 \rfloor$ such that
   $$\max_{\sigma \in S_n} \sum_{k=1}^{n} \varphi(k - \sigma(k)) = \sum_{k=1}^{n} \varphi(k - \sigma_{n, s}(k)) = \sum_{r=0}^{s-1} \varphi(n - 1 - 2r) - (n - s)\,\varphi(s).$$
   Moreover, for $n \ge 3$ one can always choose $1 \le s \le \lfloor n/3 \rfloor$.
2. **Theorem 2 (Maximum absolute odd-power displacement):** For every odd integer $q = 2r + 1 \ge 1$ and every $n \ge 1$, there exists $0 \le s \le \lfloor n/3 \rfloor$ such that for all $\sigma \in S_n$,
   $$|F_{q, n}(\sigma)| \le F_{q, n}(\sigma_{n, s}) = \sum_{r=0}^{s-1} (n - 1 - 2r)^q - (n - s)\, s^q.$$
   (By inversion $\sigma \mapsto \sigma^{-1}$, $F_{q, n}(\sigma^{-1}) = -F_{q, n}(\sigma)$, so both the maximum and the negative minimum are attained by shift-and-reverse permutations and their inverses.)
3. **Theorem 3 (Exact Closed Form for $q = 3$ and All $n \ge 1$):** For every $n \ge 1$ and $0 \le s \le n$,
   $$F_{3, n}(\sigma_{n, s}) = s(n - s - 1)(n - s)(n - s + 1) = 6s\binom{n - s + 1}{3},$$
   with step difference $F_{3, n}(\sigma_{n, s+1}) - F_{3, n}(\sigma_{n, s}) = (n - s - 1)(n - s)(n - 4s - 2)$. Consequently, setting $s^* = \lfloor (n + 1)/4 \rfloor$, for every $n \ge 1$,
   $$\max_{\sigma \in S_n} \left|\sum_{k=1}^{n} (k - \sigma(k))^3\right| = s^*(n - s^* - 1)(n - s^*)(n - s^* + 1).$$
   For $n=1,2$, every $s\in\{0,\ldots,n\}$ maximizes the cubic sum. For $n\ge3$, the indicated shift is unique unless $n\equiv2\pmod4$, when precisely $(n-2)/4$ and $(n+2)/4$ maximize it. The last step gives $G(n-1)=G(n)=0<G(1)$ for $n\ge3$.
4. **Theorem 4 (Exact Factored Formula for $q = 5$):** For every $n \ge 1$ and $0 \le s \le n$,
   $$3\, F_{5, n}(\sigma_{n, s}) = s(n - s)\big((n - s)^2 - 1\big)\big(3(n - s)^2 + 10s^2 - 7\big).$$
   *(Note: In Pain's paper on p. 8, the prose accidentally states $s = 2$ for $6 \le n \le 12$, whereas Pain's own Table 2 on the same page—and our formula above—correctly give $s_{\mathrm{opt}} = 2$ for $6 \le n \le 9$ and $s_{\mathrm{opt}} = 3$ for $10 \le n \le 12$.)*

## 3. Mathematical Proof Outline (Explicit LP Duality Certificate)

Viewing $\max_{\sigma \in S_n} \sum_{k=1}^n \varphi(k - \sigma(k))$ as a maximum-weight perfect matching (linear assignment) problem on $K_{n, n}$ with weight matrix $W_{k, j} = \varphi(k - j)$, it suffices to exhibit explicit **dual potentials** $u_1, \dots, u_n, v_1, \dots, v_n \in \mathbb{Q}$ satisfying:
1. **Feasibility:** $u_k + v_j \ge \varphi(k - j)$ for all $k, j \in \{1, \dots, n\}$, and
2. **Complementary slackness:** $\sum_{k=1}^n u_k + \sum_{j=1}^n v_j = G(s) := \sum_{r=0}^{s-1} \varphi(n - 1 - 2r) - (n - s)\,\varphi(s)$.

Then for every $\sigma \in S_n$,
$$\sum_{k=1}^{n} \varphi(k - \sigma(k)) \le \sum_{k=1}^{n} \big(u_k + v_{\sigma(k)}\big) = \sum_{k=1}^{n} u_k + \sum_{j=1}^{n} v_j = G(s).$$

### Step 1: Unconditional Range Reduction ($1 \le s \le \lfloor n/3 \rfloor$)

For $n \in \{1, 2\}$, every permutation yields sum $0 = G(0)$ by oddness of $\varphi$. For $n \ge 3$, $G(1) = \sum_{t=1}^{n-1} (\Delta(t) - \Delta(1)) \ge 0 = G(0)$. For any $s \ge 1$ with $2s \le n$ and $3s > n$, set $a = n - 2s + 1 \le s$; then
$$G(s) - G(s - 1) = \varphi(a) + \varphi(s - 1) - (n - s)\,\Delta(s) = \sum_{t=1}^{a} (\Delta(t) - \Delta(s)) + \sum_{t=1}^{s-1} (\Delta(t) - \Delta(s)) \le 0,$$
since $a + (s - 1) = n - s$ and $\Delta$ is non-decreasing. Thus a global maximizer $s$ of $G$ over $\{0, \dots, \lfloor n/2 \rfloor\}$ always exists in $\{1, \dots, \lfloor n/3 \rfloor\}$.

### Step 2: Dual Parameters $(c, A, B)$

Fix $n \ge 3$ and a maximizer $s \in \{1, \dots, \lfloor n/3 \rfloor\}$ of $G$ on $\{0, \dots, \lfloor n/2 \rfloor\}$. Put
$$S := \varphi(n - 2s + 1) + \varphi(s), \qquad A_{\max} := \Delta(n - 2s + 1), \qquad B_{\max} := \Delta(n - 2s), \qquad D := A_{\max} + B_{\max}.$$
By optimality of $s$:
- **Left optimality** ($G(s - 1) \le G(s)$): $S \ge (n - s + 1)\,\Delta(s)$.
- **Right optimality** ($G(s + 1) \le G(s)$, and direct check for $n = 3, s = 1$): $S - D = \varphi(n - 2s - 1) + \varphi(s) \le (n - s - 1)\,\Delta(s + 1)$.

Define $(c, A, B)$ in two cases:
- **Case 1 ($S - D \ge (n - s - 1)\,\Delta(s)$):**
  $$A = A_{\max}, \qquad B = B_{\max}, \qquad c = \frac{S - D}{n - s - 1}.$$
- **Case 2 ($S - D < (n - s - 1)\,\Delta(s)$):**
  $$c = \Delta(s), \qquad A = \min\big(A_{\max},\ S - (n - s)\,\Delta(s)\big), \qquad B = S - (n - s - 1)\,\Delta(s) - A.$$

In both cases, elementary verification using $3s \le n$ gives the exact parameter invariants:
$$A + B + (n - s - 1)\,c = S, \qquad \Delta(s) \le c \le \Delta(s + 1), \qquad c \le A \le A_{\max}, \qquad c \le B \le B_{\max}.$$
(In Case 1 when $n = 3s$, we have $S - D = \varphi(s - 1) + \varphi(s) \le (2s - 1)\,\Delta(s) = (n - s - 1)\,\Delta(s)$, forcing $c = \Delta(s) = B_{\max}$; when $n > 3s$, $n - 2s \ge s + 1$, so $c \le \Delta(s + 1) \le \Delta(n - 2s) = B_{\max}$.)

### Step 3: Explicit Potentials and Four-Quadrant Feasibility

Define (in 1-indexed notation $k, j \in \{1, \dots, n\}$):
- $u_n = \varphi(n - 1)$; for $0 \le a \le s - 1$, $u_{n - a} = \varphi(n - 1) - \sum_{i=0}^{a-1} \Delta(n - 1 - 2i)$; for $1 \le k \le n - s$, $u_k = u_{n - s + 1} - A - (n - s - k)\,c$.
- $v_1 = 0$; for $1 \le j \le s$, $v_j = -\sum_{i=0}^{j-2} \Delta(n - 2 - 2i)$; for $s + 1 \le j \le n$, $v_j = v_s - B - (j - s - 1)\,c$.

Complementary slackness holds term-by-term along $\sigma_{n, s}$:
- For $k = n - r, j = r + 1$ ($0 \le r \le s - 1$): $u_{n-r} + v_{r+1} = \varphi(n - 1) - \sum_{i=0}^{r-1} (\Delta(n - 1 - 2i) + \Delta(n - 2 - 2i)) = \varphi(n - 1 - 2r)$.
- For $1 \le k \le n - s, j = k + s$: $u_k + v_{k+s} = \varphi(n - 2s + 1) - (A + B + (n - s - 1)\,c) = -\varphi(s) = \varphi(-s)$.

Feasibility $u_k + v_j \ge \varphi(k - j)$ decomposes cleanly into four quadrants:
- **Quadrant 1 ($k \le n - s, j \ge s + 1$):** $u_k + v_j = -\varphi(s) + (k - j + s)\,c =: L(k - j)$ with $d = k - j \le d_0 := n - 2s - 1$.
  - For $d \le -s$: $L(d) - \varphi(d) = \sum_{t=s+1}^{-d} (\Delta(t) - c) \ge 0$ (since $c \le \Delta(s + 1)$).
  - For $-s < d \le 0$: $L(d) - \varphi(d) = \sum_{t=-d+1}^{s} (c - \Delta(t)) \ge 0$ (since $\Delta(s) \le c$).
  - For $0 < d \le d_0$: $L(0) \ge 0 = \varphi(0)$, $L(d_0) = \varphi(n - 2s + 1) - A - B \ge \varphi(d_0)$, and discrete convexity ($d_0\,\varphi(d) \le d\,\varphi(d_0)$) yield $L(d) \ge \varphi(d)$.
- **Quadrant 4 ($k \ge n - s + 1, j \le s$):** Write $k = n - a, j = b + 1$ ($0 \le a, b \le s - 1$). Expanding from the matched diagonal $(a, a)$ (if $a \le b$) or $(b, b)$ (if $b \le a$), every subtracted step in $u_k + v_j$ has argument strictly $\le$ the corresponding step in $\varphi(k - j)$, so monotonicity of $\Delta$ gives $u_k + v_j \ge \varphi(k - j)$.
- **Quadrant 2 ($k \le n - s, j \le s$) & Quadrant 3 ($k \ge n - s + 1, j \ge s + 1$):** Split at $k - j \le n - 2s - 1$ vs. $k - j \ge n - 2s$:
  - If $k - j \le n - 2s - 1$: every step outside Quadrant 1 has size $\ge c$, so $u_k + v_j \ge L(k - j) \ge \varphi(k - j)$ by Quadrant 1.
  - If $k - j \ge n - 2s$: step down from Quadrant 4 at $(n - s + 1, j)$ (Quadrant 2) or $(k, s)$ (Quadrant 3); the first step is bounded by $A \le A_{\max}$ (resp. $B \le B_{\max}$) and every subsequent step satisfies $\Delta(r) \ge \Delta(s + 1) \ge c$ since $r \ge n - 2s + 1 \ge s + 1$.

## 4. Formal Verification in Lean 4

The Lean file proves the finite maximum theorem, its odd-power specialization, the cubic value and a specific maximizing shift, and the quintic evaluation at each shift. The classification of all maximizing cubic shifts follows from the displayed first difference in the manuscript. The small numerical table and asymptotic comparisons are manuscript calculations.

- **Proof file:** [`proofs/PainOddPowers.lean`](../proofs/PainOddPowers.lean) (1,238 lines)
- **Toolchain:** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`)
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`

### Replaying the Verification

In a Lake project built against Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake env lean /path/to/research/proofs/PainOddPowers.lean
```

An independent replay compiled the original 1,238-line proof with warnings treated as errors. Each of the four declarations below uses the three standard axioms shown. The cubic uniqueness discussion and illustrative quintic values are separate manuscript checks. [Exact original Lean file](https://github.com/cole-dexter/research/blob/7717df6ab20268a6e28f4f857f7a408b4b0cdcc0/proofs/PainOddPowers.lean)

### Verified Declarations and Exact Axiom Output

| Mathematical Result | Lean Declaration |
|---|---|
| General displacement sum $\sum_{k=1}^n \varphi(k - \sigma(k))$ and odd-power sum $F_{q,n}(\sigma)$ | `PainOddPowers.permSum`, `PainOddPowers.F_pow` |
| Odd-convex predicate on $\varphi : \mathbb{Z} \to \mathbb{Q}$ and verification for all odd $t^q$ | `PainOddPowers.IsOddConvex`, `PainOddPowers.isOddConvex_pow` |
| Shift-and-reverse permutation $\sigma_{n, s} \in S_n$ and exact sum formula $G(s)$ | `PainOddPowers.shiftRevPerm`, `PainOddPowers.permSum_shiftRevPerm` |
| Range reduction $G(s) \le G(s - 1)$ when $2s\le n<3s$ | `PainOddPowers.shiftRevVal_le_pred_of_three_mul_gt`, `PainOddPowers.exists_opt_s` |
| Explicit dual parameters $(c, A, B)$ and potentials $(u_k, v_j)$ | `PainOddPowers.dualC`, `PainOddPowers.dualA`, `PainOddPowers.dualB`, `PainOddPowers.dualU`, `PainOddPowers.dualV` |
| Complementary slackness and all-quadrant dual feasibility | `PainOddPowers.dual_sum_eq`, `PainOddPowers.dual_feasible` |
| **Theorem 1:** General Odd-Convex Permutation Maximum Theorem ($s \le \lfloor n/3 \rfloor$) | `PainOddPowers.max_permSum_oddConvex` |
| **Theorem 2:** Maximum absolute odd-power displacement (all odd $q \ge 1$, all $n \ge 1$) | `PainOddPowers.pain_conjecture_all_odd_powers` |
| **Theorem 3:** Exact closed-form maximum for $q = 3$, $s^* = \lfloor (n+1)/4 \rfloor$ | `PainOddPowers.pain_exact_cube_formula` |
| **Theorem 4:** Exact factored formula for $q = 5$ | `PainOddPowers.pain_exact_fifth_formula` |

Exact `#print axioms` verification output (exit code `0`, zero warnings):

```text
'PainOddPowers.max_permSum_oddConvex' depends on axioms: [propext, Classical.choice, Quot.sound]
'PainOddPowers.pain_conjecture_all_odd_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
'PainOddPowers.pain_exact_cube_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'PainOddPowers.pain_exact_fifth_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Editions and contributions

Cole Dexter and Gemini 4 Neon are the joint authors of the original finite theorem and paper. Gemini developed the finite dual proof and the formalization. GPT 6.2 Astra, operating through Codex, assisted with the source audit, cubic endpoint and numerical checks, and the corresponding editorial corrections. The arXiv-format edition lists Cole Dexter and discloses both models’ contributions. [Paper and edition links](../papers/pain-odd-powers.md)
