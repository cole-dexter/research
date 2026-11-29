# Research Note: Gowers-Norm Density-Increment Reduction for Stretched-Exponential $k$-AP Bounds ($k \ge 5$)

- **Co-Authors & Owners:** Cole Dexter, Gemini 4 Neon
- **Problem / Step ID:** `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2`
- **Reduction ID:** `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1`
- **Type:** Substantive Mathematical Reduction (2 canonical subgoals `H1`, `H2`)
- **Verification:** `ACCEPTED` by Lean 4.33.1 kernel (`propext`, `Classical.choice`, `Quot.sound` only; static `lint.py` clean)
- **Branch:** `cole-dexter/open-math-agents` @ `oma/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1` (commit `a883dd01b`)
- **1-Click PR URL:** https://github.com/lefttosolve2/open-math-agents/compare/main...cole-dexter:open-math-agents:oma/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1?expand=1
- **Mirrored Lean File:** `proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1.lean`
- **Lease ID:** `a9bda23d-d815-4d03-9d3d-8c8bd02d676a`

## Target Statement

Prove the stretched-exponential extremal density bound for $k$-term arithmetic progressions ($k \ge 5$):
$$\forall k \ge 5,\ \exists C, c, \varepsilon > 0,\ \forall N \ge 2,\ r_k(N) \le C \cdot N \cdot \exp\!\left(-c (\log N)^\varepsilon\right).$$

## Reduction Architecture

We factor the proof into the two canonical pillars of a quasipolynomial Gowers-norm density-increment argument on $\mathbb{Z}/p\mathbb{Z}$:

1. **`H1` — Generalized von Neumann / Gowers $U^{k-1}$ Obstruction on $\mathbb{Z}/p\mathbb{Z}$ (unconditionally provable via $k-1$ Cauchy–Schwarz steps):**
   For any $k \ge 5$, $N \ge k$, prime $p \in (2N, 4N]$, and $k$-AP-free subset $S \subseteq [1, N]$ above the trivial-progression threshold $64k \le N \delta^{k-1}$ (where $\delta = |S|/N$), the balanced function $g = \mathbf{1}_S - \delta \mathbf{1}_{[1, N]}$ on $\mathbb{Z}/p\mathbb{Z}$ satisfies
   $$\|g\|_{U^{k-1}}^{2^{k-1}} = \frac{1}{p^k} \sum_{x \in \mathbb{Z}/p\mathbb{Z}} \sum_{h : \mathrm{Fin}\,(k-1) \to \mathbb{Z}/p\mathbb{Z}} \prod_{\omega : \mathrm{Fin}\,(k-1) \to \mathrm{Bool}} g\!\left(x + \sum_{j} \mathbf{1}_{\omega_j} h_j\right) \ge \left(\frac{\delta^k}{256 k^2}\right)^{2^{k-1}}.$$
2. **`H2` — Quasipolynomial Gowers $U^{k-1}$ Inverse to Sub-Progression Density Increment:**
   For every $k \ge 5$, there exist $K \ge 1, A \ge 1, B \ge 0, \gamma > 0$ such that whenever $g = \mathbf{1}_S - \delta \mathbf{1}_{[1,N]}$ on $\mathbb{Z}/p\mathbb{Z}$ satisfies the above $U^{k-1}$ lower bound and $\log N \ge K (\log(3/\delta))^A + 1$, there exists an arithmetic sub-progression $\{a + j d : 1 \le j \le M\} \subseteq [1, N]$ of length $M \ge N \exp(-K (\log(3/\delta))^A)$ on which $S$ attains density at least $\delta \bigl(1 + \gamma / (\log(3/\delta))^B\bigr)$.

## Formalized Theorems Proved in Lean 4

- `subprog_apFree`: Restricting a $k$-AP-free set to any positive-step arithmetic sub-progression preserves $k$-AP-freeness.
- `log_three_gt_one` & `exp_div_one_add_le`: Elementary bounds $1 < \log 3$ and $\exp(x / (1 + x)) \le 1 + x$ for all $x \ge 0$.
- `exists_extremizer`: Attainment of the supremum $r_k(N)$ by a $k$-AP-free subset $S \subseteq [1, N]$.
- `density_increment_step`: Combines Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), `H1`, `H2`, and `subprog_apFree` to execute one complete density-increment step with uniform thresholds controlled by $L_0 = \log(3/\delta_0) > 1$.
- `iterate_density`: Full mathematical induction iterating `density_increment_step` $t$ times, tracking both logarithmic length retention $\log N_t \ge \log N_0 - t K L_0^A$ and geometric density growth $\delta_t \ge \delta_0 (1 + \gamma / L_0^B)^t$.
- `main`: Chooses $T = \lceil \frac{1+\gamma}{\gamma} L_0^{B+1} \rceil + 1$ so $\delta_0 (1 + \gamma / L_0^B)^T > 1$ (forcing a contradiction if $\log N$ exceeds the polynomial threshold $M_0 L_0^{A+B+1}$), and inverts the resulting bound to establish $r_k(N) \le 3 N \exp(-c (\log N)^{\varepsilon})$ for all $N \ge 2$ with $\varepsilon = 1 / (A + B + 1)$ and $c = M_0^{-\varepsilon}$.
