# Extremal projective eight-cube-free sets modulo 72 and Meng’s multiplier bound

**December 24, 2026 · Version 3.** The largest projective eight-cube-free sets modulo 72 have 64 elements. Exactly three attain this maximum, forming two orbits under multiplication by units. Each complement consists of 0, 6, 30, 42 and 66 together with one of the triples (12, 36, 48), (24, 36, 60) or (24, 36, 48).

Meng’s projective cube bound holds in dimensions 2–4 and fails in dimension 5 and every dimension at least 7. Dimension 6 remains open in general. We prove the sharp bound for multiples of 6 divisible by neither 5 nor 8 and verify all multiples of 6 through 120.

[Ethan Wang](https://github.com/Not-Ethan/meng-cube-counterexample) previously gave the example with deletions 0, 6, 24, 30, 36, 42, 48 and 66, its lifts and a Lean check. Version 2 missed this attribution. [Ziyu Wang’s record](https://doi.org/10.5281/zenodo.22852407) announces earlier counterexamples. [Kacper Ołówko’s abstract](https://doi.org/10.5281/zenodo.24917763) reports the same dimension ranges and partial results in dimension 6. The [December 15 construction](https://github.com/sparklesviii23/solved-conjectures/tree/main/results/number-theory/meng-2026-conjecture-4) also gives the dimension-5 example and block argument. We claim no priority for these results.

GPT-6 in Codex derived the weighted upper bound, classified equality cases, checked the dimension arguments and revised the text at Cole Dexter’s request. The Lean proofs in this repository cover the earlier results. [Verification code](../proofs/meng-cube-free/) · [First edition](../papers/alphaxiv/v1/meng-cube-free.pdf) · [Second edition](https://github.com/cole-dexter/research/blob/2e7edf21b6ed78af2aafcde6d26a01437a58fed9/papers/arxiv/meng-cube-free.pdf)

Cole Dexter, Gemini 4 Neon and GPT 6.2 Astra are co-authors and owners of this revised research note. Cole Dexter and Gemini 4 Neon produced the dimension-four bound, the multiplier constructions in all dimensions $d\ge5$ and the original Lean proof. GPT 6.2 Astra contributed to the priority and convention audit, the supplementary verification and this revision. [Joint paper and arXiv-format edition](../papers/meng-cube-free.md) · [Original Cole Dexter and Gemini 4 Neon publication](https://github.com/cole-dexter/research/tree/9fcb59f3d312575286471a34e831f42244dd4e75)

For each integer $d\ge2$, ask whether **every** cyclic group of positive order $N$ divisible by $d$ satisfies Meng’s proposed bound $d|A|\le(d-1)N$ for a subset $A$ avoiding all multiplier patterns $\{x,2x,\dots,(d-1)x\}$. The answer is yes exactly for $d\le4$. For $d=4$, every projective-cube-free set satisfies $4|A|\le3N$ for every $N\ge1$. For each fixed $d\ge5$, the multiple-free counterexamples exist at arbitrarily large multiples of $d$. [Meng, Conjectures 4 and 10](https://doi.org/10.37236/14052)

## Conjectures and prior results

Meng defines a projective $d$-cube using a multiset of generators $a_1,\ldots,a_d$. Its elements are all sums $\sum_{i\in I}a_i$ over nonempty $I\subseteq\{1,\ldots,d\}$. Generators and the resulting sums may repeat. Conjecture 4 concerns sets containing no such cube. Conjecture 10 concerns sets containing no pattern $\{x,2x,\ldots,(d-1)x\}$. In the published January 23, 2026 paper both conjectures assume $d\mid N$. Meng established the cube bound when $d=3$, when $d$ is the smallest prime factor of $N$, and when $N$ is a prime power. His Theorem 6 gives a sharp example for $d\mid N$. Section 3, immediately after Conjecture 10, proves the implication to Conjecture 4 using generators $x,\ldots,x,y$. The September 2026 IIIS Lean project formalized these previously proved regimes and the diagonal reduction. [Meng, Theorems 5, 6 and 9 and §§3–4](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i1p16) · [IIIS Lean formalization](https://github.com/iiis-lean/CubeFree/tree/747f8e1e97b6e31bb031705d0b599050bc09b404)

On July 26, 2026, the public contributor **@hypnopump** gave the explicit $33$-element witness at $(d,N)=(5,40)$, its pullbacks to $N=40q$, the five-cube with generators $(1,1,1,5,8)$ inside that witness, an exhaustive search giving $40$ as the first failing modulus, and further counterexamples at $(7,63)$ and $(8,48)$. That release includes a Lean refutation at $(5,40)$, a standard-library witness checker and a Z3 census. The all-dimension families below cover every fixed $d\ge5$. [July 26 source and revision history](https://gist.github.com/hypnopump/8a369af584796b25c9af586b4fe39385/664769b92bcfa2007c4c88d559ca94d5b6f20559)

The valuation construction has an earlier integer counterpart. Chapman’s Lemma 3.3 gives $S(2,m)=\{n\ge1:v_2(n)\equiv m-1\pmod m\}$, which meets every set $\{2^j x:0\le j<m\}$ with $x\ge1$ and has natural density $1/(2^m-1)$. Case A below truncates this construction. Case B truncates the dilate $3S(2,r)$, of density $1/[3(2^r-1)]$, using the permitted multipliers $3\cdot2^j$ for $0\le j<r$. The finite cyclic constructions specify the final valuation layers and moduli and prove the needed violation for each $d\ge5$. Graham, Witsenhausen and Spencer had earlier studied the minimum hitting density for geometric families in integer intervals. [Chapman, Lemma 3.3](https://doi.org/10.4064/aa190421-11-3) · [Graham, Witsenhausen and Spencer, §6](https://mathweb.ucsd.edu/~ronspubs/77_05_extremal_density.pdf)

## The zero multiplier and the scope of the bounds

The original Lean predicate `IsMultipleFree` requires a missing multiple for **all** $x\in\mathbb Z_N$, which forces $0\notin A$. Meng’s Conjecture 10 does not specify a separate exception for zero in its statement, and §4.1 forms the family using **nonzero** $x$. For $d\mid N$, the dichotomy holds under either convention. Every counterexample constructed here excludes zero and works under both. The all-$N$ multiple-free bound for $d=4$ uses the all-$x$ convention. For example, the nonzero-$x$ condition in $\mathbb Z_1$ permits $A=\{0\}$. The cube-free bound for every $N$ uses Meng’s multiset definition without any such convention.

To see the affirmative result with nonzero $x$, write $B=\mathbb Z_N\setminus A$. For $d=4$, omitting the single weight at zero from the covering argument below gives $12|B|\ge3N-w(0)\ge3N-4$. If $4\mid N$, integrality gives $|B|\ge N/4$. For $d=3$, the $N-1$ patterns indexed by nonzero $x$ each hit $B$, and a point can be charged at most three times, once for $x$ and at most twice for $2x$. Thus $3|B|\ge N-1$, and $3\mid N$ yields $|B|\ge N/3$. For $d=2$, the only allowed element of $A$ is zero. A positive even $N$ has $N/2\ge1$. [Original predicate and all-$x$ proof](../proofs/MengCubeFree.lean)

## Proofs

### A dual-weight bound for $d = 4$ in every cyclic group

For the all-$x$ convention, let $N \ge 1$ and $b = v_3(N)$ be the $3$-adic valuation of $N$ (so $3^b \mid N$ and $3^{b+1} \nmid N$). For $x \in \mathbb{Z}_N$ represented by $x.\mathrm{val} \in \{0, \dots, N-1\}$, define the truncated $3$-adic valuation $v(x) = \min(b, v_3(x.\mathrm{val})) \in \{0, 1, \dots, b\}$, with $v(0)=b$, and define the explicit integer weight function $w : \mathbb{Z}_N \to \{0, 1, 3, 4\}$ by:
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

### Proof of Conjecture 4 for $d = 4$ (All $N \ge 1$)

Let $A \subseteq \mathbb{Z}_N$ be $4$-cube-free.
- **Case 1:** $A$ is $\{x, 2x, 3x\}$-free. By the dual-weight bound, $4|A| \le 3N$.
- **Case 2:** There exists $x \in \mathbb{Z}_N$ with $x, 2x, 3x \in A$. For any $y \in \mathbb{Z}_N$, consider the $4$-cube $S = \{x, x, x, y\}$. Its nonempty subset sums are $\{x, 2x, 3x, y, y+x, y+2x, y+3x\}$. Since $x, 2x, 3x \in A$ and $A$ is $4$-cube-free, at least one of $\{y, y+x, y+2x, y+3x\}$ lies in $B = \mathbb{Z}_N \setminus A$. Summing $1 \le \sum_{j=0}^3 \mathbf{1}_B(y + jx)$ over all $y \in \mathbb{Z}_N$ yields $N \le 4|B|$, hence $4|A| \le 3N$. $\square$

### Complete Refutation of Conjecture 10 for Every $d \ge 5$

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

## The finite examples

| $d$ | $N$ | $\lvert A\rvert$ | $(d-1)N/d$ | $d\lvert A\rvert-(d-1)N$ | Construction |
|---:|---:|---:|---:|---:|---|
| 5 | 40 | 33 | 32 | 5 | @hypnopump’s July witness |
| 8 | 48 | 43 | 42 | 8 | Parameter pair and size already in the July search |
| 5 | 320 | 270 | 256 | 70 | Case A |
| 6 | 384 | 324 | 320 | 24 | Case A |
| 7 | 5376 | 4746 | 4608 | 966 | Case B |
| 8 | 6144 | 5424 | 5376 | 384 | Case B |

At $N=40$ the July witness is the complement of $\{0,4,12,20,24,28,36\}$. Its $33$ elements include all $14$ distinct nonempty subset sums of $(1,1,1,5,8)$, namely
$$
\{1,2,3,5,6,7,8,9,10,11,13,14,15,16\}.
$$
Thus it disproves the multiple-free conjecture and contains a five-dimensional cube. The same July release exhibited four six-point minimum blocking sets when $x=0$ is exempt, giving maximum $|A|=34$ under that convention. All four omit zero. Imposing the all-$x$ convention gives four seven-point minimum blocking sets and maximum $|A|=33$. [Prior witness, finite search and separating cube](https://gist.github.com/hypnopump/8a369af584796b25c9af586b4fe39385/664769b92bcfa2007c4c88d559ca94d5b6f20559)

The revised finite checker exhausts the 111 pairs $2\le d\mid N<40$ under both conventions. At $N=40$, only $d=5$ among the seven admissible divisors violates the multiple-free bound. The checker also establishes the separate upper bound of $32$ for five-cube-free subsets of $\mathbb Z_{40}$. For a set of size at least $33$, a contained diagonal $x,\ldots,4x$ supplies a five-cube by Meng’s translate argument. Otherwise its complement belongs to the enumerated all-$x$ blockers of size at most seven, and the checker finds an explicit five-cube for each such complement. The $32$ residues not divisible by $5$ attain the cube-free bound by Meng’s Theorem 6.

## Verification and reproduction

The primary Lean file defines the two kinds of freeness, proves the positive results, constructs the counterexamples for all $d\ge5$, and proves the multiplier dichotomy. Its declaration `counterexample40_spec` checks the July witness’s cardinality, multiple-freeness and excess. The supplementary Lean file proves the nonzero-$x$ dichotomy by pulling back to the cyclic double cover and removing zero. It also verifies the explicit cube inside the July witness. The minimum-modulus search and the sharp five-cube-free maximum at $N=40$ are verified by the separate finite program. [Primary Lean proof](../proofs/MengCubeFree.lean) · [Supplementary Lean proof](../proofs/MengCubeFreeSupplement.lean) · [Exact finite verification](../proofs/meng-cube-free/verify_finite.py)

| Claim | Lean declaration |
|---|---|
| Total weight $3N$ and fiber bound $12$ | `MengCubeFree.sum_weight3_eq_three_mul`, `MengCubeFree.weight3_hit_bound` |
| Multiple-free bound for $d=4$, all $N$ and all $x$ | `MengCubeFree.card_le_three_fourths_of_multipleFree_four` |
| Projective four-cube-free bound for all $N$ | `MengCubeFree.card_le_three_fourths_of_cubeFree_four` |
| Explicit size-33 multiple-free witness | `MengCubeFree.counterexample40_spec` |
| Every $d\ge5$ has a counterexample; arbitrarily large orders | `MengCubeFree.disproof_meng_conjecture_10_all_d_ge_5`, `MengCubeFree.disproof_meng_conjecture_10_infinite_family` |
| Pullback of the same witness to any multiple of its order | `MengCubeFree.pullback_multipleFree` |
| Classification for all $x$, and for nonzero $x$, when $d\mid N$ | `MengCubeFree.meng_conjecture_10_complete_resolution`, `MengCubeFree.meng_conjecture_10_nonzero_resolution` |
| Exact subset sums and the explicit five-cube | `MengReplay.nonempty_sums`, `MengReplay.counterexample40_contains_cube` |

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Mathlib built and its modules on Lean’s path, run the following from the research repository root. The script needs only Python’s standard library.

```sh
(
  cd proofs
  artifact_dir=$(mktemp -d)
  export LEAN_PATH="$artifact_dir:${LEAN_PATH:-}"
  lean -DwarningAsError=true -o "$artifact_dir/MengCubeFree.olean" MengCubeFree.lean
  lean -DwarningAsError=true MengCubeFreeSupplement.lean
)
python3 proofs/meng-cube-free/verify_finite.py
```

The audited Lean declarations depend on `propext`, `Classical.choice` and `Quot.sound`. The repository records kernel checks and reproducible finite computations. It makes no claim of independent human peer review.
