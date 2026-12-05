# All-path bounds for isolated defects and Bresenham bounds for equal-length single-arch profiles

**Cole Dexter and Gemini 4 Carbon (Antigravity) · Technical note · December 2, 2026**

Let $r, s \ge 1$ be integers and $a = (a_0, \dots, a_r) \in \mathbb{R}^{r+1}$, $b = (b_0, \dots, b_s) \in \mathbb{R}^{s+1}$ be arbitrary real profiles, allowing collinear lower-hull contacts, shared lower-hull slopes, and repeated anti-diagonal sums. Write $\underline{a}, \underline{b}$ for their lower convex envelopes, $J_A = \{i : a_i = \underline{a}(i)\}$, $J_B = \{j : b_j = \underline{b}(j)\}$, $\delta_i^A = \mathbf{1}[a_i \gt \underline{a}(i)]$, $\delta_j^B = \mathbf{1}[b_j \gt \underline{b}(j)]$, $S_k = \{a_i + b_j : 0 \le i \le r,\; 0 \le j \le s,\; i + j = k\}$ (as a set of distinct real numbers), $c_{\min}(k) = \min S_k$, $\underline{c} = \underline{a} \square \underline{b}$, $\delta_k^C = \mathbf{1}[c_{\min}(k) \gt \underline{c}(k)]$, $\mathrm{less}(i, j) = |\{z \in S_{i+j} : z \lt a_i + b_j\}|$, and
$$
G_{i,j}(a, b) = 2\,\mathrm{less}(i, j) + \delta_{i+j}^C - \delta_i^A - \delta_j^B \qquad (0 \lt i + j \lt r + s).
$$
In [single-defect-and-slope-excess.md](single-defect-and-slope-excess.md), we proved $\sum_{k=1}^{r+s-1} G_{i_k(p), j_k(p)}(a, b) \ge 0$ along every north/east grid path $p$ whenever $D_A = \sum_{i=1}^{r-1} \delta_i^A \le 1$. Here we extend the theory in two directions:

1. **Arbitrary numbers of isolated defects ($\delta_i^A \cdot \delta_{i+1}^A = 0$) at arbitrary unequal and coprime $(r, s)$:** Every monotone grid path $p$ still satisfies $\sum_{k=1}^{r+s-1} G_{i_k(p), j_k(p)}(a, b) \ge 0$ against **any** real companion $b \in \mathbb{R}^{s+1}$ with all ties allowed (Theorem 1), settling the consecutive-row Brunn–Minkowski bound whenever at least one summand on each side omits no two consecutive row endpoints. We also show why the naive single-vertical-step charging rule fails when many negative columns accumulate: an explicit coprime $(r, s) = (14, 13)$ construction forces six negative columns to charge the same vertical step $(14, 11) \to (14, 12)$ in column $14$ where the column surplus is only $5 \lt 6$, while the path gain ($+134$) and global minimum over all $\binom{27}{14} = 20{,}058{,}300$ paths ($+42$) remain strictly positive because separated contact anti-diagonals discharge the debt earlier (Proposition 1).
2. **Equal-length single-arch profiles with adjacent defects ($r = s = N$, $J_A = J_B = \{0, N\}$):** Once both profiles contain adjacent defects, individual zero-weight monotone paths can have negative gain—for $a = b = (0, 1, 2, 0)$, the path `ENEENN` has gain $-1$ and Bresenham weight $0$, while $\Phi_{3, 3}(a, a) = 0$. Targeting the Bresenham-weighted functional directly, we prove $\Phi_{N, N}(a, b) \ge \#\{0 \le m \lt N : b_{m+1} - a_{m+1} \ne b_m - a_m\} \ge 0$ for **all** $N \ge 1$ whenever $b - a$ is monotone (Theorem 2, extending [self-profile.md](self-profile.md) and [sheared-profile.md](sheared-profile.md) to nonlinear monotone differences and arbitrary relative chord slopes), prove the unconditional pure-positivity staircase bound $L(\gamma_\pm)(a, b) \ge N - 1$ (and hence $\Phi_{N, N}(a, b) \ge 0$ without monotonicity of $b - a$) for all $1 \le N \le 4$ (Theorem 3), and exhibit an $N = 6$ counterexample refuting the naive reduction $\Phi_{N, N}(a, b) \ge \Phi_{N, N}(a + b, a + b)$.

---

## 1. All-path envelope theorem for arbitrary numbers of isolated defects

**Theorem 1 (Isolated Multi-Defect All-Path Envelope and Consecutive-Slice Theorem).** Let $r, s \ge 1$ be **arbitrary** (possibly unequal or coprime) integers, let $a \in \mathbb{R}^{r+1}$ have **isolated interior defects**, i.e.,
$$
\delta_i^A \cdot \delta_{i+1}^A = 0 \qquad \text{for all } 1 \le i \lt r - 1
$$
(allowing up to $\lfloor r/2\rfloor$ missed lower-hull contacts), and let $b \in \mathbb{R}^{s+1}$ be **arbitrary** (allowing arbitrary adjacent-defect runs and all ties). Then **every** north/east monotone path $p$ from $(0, 0)$ to $(r, s)$ satisfies
$$
\sum_{k=1}^{r+s-1} G_{i_k(p),\, j_k(p)}(a, b) \ge 0, \tag{1}
$$
and hence $\Phi_{r, s}(a, b) \ge 0$. Consequently, if finite noncollinear planar sets $A, B \subset \mathbb{R}^2$ occupy $r + 1$ and $s + 1$ consecutive equally spaced parallel lines, and on the left at least one of $A, B$ misses no two consecutive row minima while on the right at least one of $A, B$ misses no two consecutive row maxima, then
$$
\tau(A + B) \ge \left(1 + \frac{s}{r}\right)\tau(A) + \left(1 + \frac{r}{s}\right)\tau(B) \ge \big(\sqrt{\tau(A)} + \sqrt{\tau(B)}\big)^2.
$$

*Proof.* Write $0 = v_0 \lt v_1 \lt \dots \lt v_Q = s$ for the ordered lower-hull contact set $J_B$ of $b$. Along any monotone path $p$, every interior vertex $(i, j)$ with $j \in J_B$ satisfies $\delta_j^B = 0$ and hence $G_{i, j}(a, b) \ge 0$ (Theorem 2(3) of [canonical-slice-and-envelope.md](canonical-slice-and-envelope.md)). The remaining vertices of $p$ partition into pairwise disjoint contiguous subpaths $S_q = \{p_k : v_{q-1} \lt j_k(p) \lt v_q\}$ inside each open arch strip of $b$ with $s_q := v_q - v_{q-1} \ge 2$. Let $b^{(q)} = b|_{[v_{q-1}, v_q]} \in \mathbb{R}^{s_q + 1}$. Because $0, r \in J_A$ and $v_{q-1}, v_q \in J_B$, Theorem 3(2) of [single-defect-and-slope-excess.md](single-defect-and-slope-excess.md) gives
$$
G_{i,\; v_{q-1} + \tilde{j}}(a, b) \ge G_{i,\; \tilde{j}}\big(a,\; b^{(q)}\big)
$$
for every $(i, v_{q-1} + \tilde{j}) \in S_q$ ($0 \le i \le r$, $1 \le \tilde{j} \le s_q - 1$, so $0 \lt i + \tilde{j} \lt r + s_q$). Thus (1) reduces to showing that when $s \ge 2$ and $J_B = \{0, s\}$ is a **single arch**, **every** monotone subpath $\pi$ in $[0, r] \times [1, s - 1]$ from any $(x_{\mathrm{in}}, 1)$ to any $(x_{\mathrm{out}}, s - 1)$ ($0 \le x_{\mathrm{in}} \le x_{\mathrm{out}} \le r$) satisfies $\sum_{(i, j) \in \pi} G_{i, j}(a, b) \ge 0$.

Subtract the base-chord slope $(b_s - b_0)/s$ from both $a$ and $b$, and shift constants so that $b_0 = b_s = 0$, $b_1, \dots, b_{s-1} \gt 0$ (with $\delta_j^B = 1$ for $1 \le j \le s - 1$), and $\min_{0 \le i \le r} \underline{a}(i) = 0$. Choose any contact $i_L \in J_A$ attaining $\underline{a}(i_L) = 0$. By convexity of $\underline{a}$, $\underline{a}$ is nonincreasing on $[0, i_L]$ and nondecreasing on $[i_L, r]$. On column $i_L$ itself, $\delta_{i_L}^A = 0$ gives $G_{i_L, j} \ge 0$. Reversing $(i, j) \mapsto (r - i, s - j)$ maps the prefix of $\pi$ in $[0, i_L - 1] \times [1, s - 1]$ onto a subpath in $[r - i_L + 1, r] \times [1, s - 1]$ where the reversed lower hull is nondecreasing from $0$. By symmetry, it suffices to prove $\sum_{(i, j) \in \pi,\; i \ge i_1} G_{i, j} \ge 0$, where $i_1 = \max(i_L + 1, x_{\mathrm{in}})$ (if $x_{\mathrm{out}} \lt i_1$, the sum is empty).

Let $[j_1^{(i)}, j_2^{(i)}] \subseteq [1, s - 1]$ be the contiguous vertical run of $\pi$ in each visited column $i \in \{i_1, \dots, x_{\mathrm{out}}\}$ (with $j_2^{(x_{\mathrm{out}})} = s - 1$). Define the pending contact-anti-diagonal potential for $i_1 - 1 \le x \le x_{\mathrm{out}}$ and $1 \le y \le s - 1$:
$$
N_R^\pi(x, y) := \#\big\{c \in [i_1, x] : \delta_c^A = 1 \;\text{and}\; (c - 1) + s \gt x + y\big\}.
$$
Clearly $N_R^\pi(i_1 - 1, j_1^{(i_1)}) = 0$ (empty index range $[i_1, i_1 - 1]$) and $N_R^\pi(x_{\mathrm{out}}, s - 1) = 0$ (since $c \le x_{\mathrm{out}} \implies (c - 1) + s \le x_{\mathrm{out}} + s - 1$). Moreover, $j_1^{(i)} = j_2^{(i - 1)}$ at each horizontal transition $(i - 1, j_2^{(i-1)}) \to (i, j_1^{(i)})$. By `potential_telescope_nonneg` in [IsolatedDefectsAndSingleArch.lean](../../proofs/planar-triangulation/IsolatedDefectsAndSingleArch.lean), it suffices to establish the column-step inequality
$$
\sum_{j = j_1}^{j_2} G_{i, j} + N_R^\pi(i, j_2) - N_R^\pi(i - 1, j_1) \ge 0 \tag{2}
$$
for every $i \in \{i_1, \dots, x_{\mathrm{out}}\}$ and $1 \le j_1 \le j_2 \le s - 1$.

Fix such $i$ and $[j_1, j_2]$. Let $J_{\mathrm{drop}} = \{y \in [j_1, j_2] : \exists c \in [i_1, i - 1] \text{ with } \delta_c^A = 1 \text{ and } (c - 1) + s = i + y\}$, and put $q = |J_{\mathrm{drop}}|$. For each $y \in J_{\mathrm{drop}}$ with witness $c \in [i_1, i - 1]$, isolation $\delta_c^A \delta_{c-1}^A = 0$ gives $c - 1 \in J_A \cap [i_L, r]$. Since $\underline{a}$ has a nonnegative supporting slope at $c - 1$ and $\underline{b} \equiv 0$ has supporting slopes $[0, \infty)$ at $s$, Theorem 1(1) of [single-defect-and-slope-excess.md](single-defect-and-slope-excess.md) gives $(c - 1) + s \in J_C$, so $\delta_{i + y}^C = 0$ and $c_{\min}(i + y) = a_{c-1} + b_s = a_{c-1}$.

- **Case 1 ($\delta_i^A = 0$):** Here $N_R^\pi(i, j_2) - N_R^\pi(i - 1, j_1) = -q$. Every $j \in [j_1, j_2]$ satisfies $G_{i, j} \ge 0$. At each $y \in J_{\mathrm{drop}}$, monotonicity of $\underline{a}$ on $[i_L, r]$ gives $a_{c-1} = \underline{a}(c - 1) \le \underline{a}(i) = a_i \lt a_i + b_y$, so $(c - 1, s) \in S_{i+y}$ certifies $\mathrm{less}(i, y) \ge 1$ and $G_{i, y} \ge 2(1) + 0 - 0 - 1 = +1$. Thus $\sum_{j=j_1}^{j_2} G_{i, j} \ge q$, proving (2).

- **Case 2 ($\delta_i^A = 1$):** By isolation, $i \lt r$, $i - 1, i + 1 \in J_A \cap [i_L, r]$, and $2 a_i \gt a_{i-1} + a_{i+1}$, so $G_{i, j} \ge -1$ and $G_{i, j} + G_{i, j+1} \ge 0$ for all $1 \le j \le s - 2$ ([three-line-envelope.md](three-line-envelope.md)). Also $N_R^\pi(i, j_2) - N_R^\pi(i - 1, j_1) = \mathbf{1}[j_2 \le s - 2] - q$. Notice that $j = s - 1$ (where $i + (s - 1) = (i - 1) + s \in J_C$) satisfies the exact same contact equations as a dropout row with $c = i$: put $\widetilde{J} = J_{\mathrm{drop}}$ if $j_2 \le s - 2$, and $\widetilde{J} = J_{\mathrm{drop}} \cup \{s - 1\}$ if $j_2 = s - 1$. Because distinct defects $c \lt c'$ in $[i_1, i]$ satisfy $c' - c \ge 2$, consecutive elements of $\widetilde{J}$ satisfy $y' - y \ge 2$. Every $y \in \widetilde{J}$ (with $i + y = (c - 1) + s$, $c \le i$) obeys three properties:
  1. **Even nonnegativity:** $(c - 1, s) \in S_{i+y}$ gives $a_{c-1} \le \underline{a}(i) \lt a_i \lt a_i + b_y$, so $\mathrm{less}(i, y) \ge 1$; since $\delta_{i+y}^C = 0$, $G_{i, y} = 2(\mathrm{less}(i, y) - 1) \in \{0, 2, 4, \dots\}$.
  2. **Neighbor upgrade:** If $y \gt 1$ and $G_{i, y-1} = -1$, then $(i, y - 1)$ minimizes $S_{i+y-1}$; comparing with $(i - 1, y)$ gives $a_i + b_{y-1} \le a_{i-1} + b_y$. Since $2 a_i \gt a_{i-1} + a_{i+1}$ and $b_{y-1} \gt 0$, we obtain
     $$
     a_{c-1} \le a_{i+1} \lt a_{i+1} + b_{y-1} \lt 2 a_i - a_{i-1} + b_{y-1} \le a_i + b_y,
     $$
     exhibiting two distinct sums $\{a_{c-1},\; a_{i+1} + b_{y-1}\} \subseteq S_{i+y}$ strictly below $a_i + b_y$, hence $\mathrm{less}(i, y) \ge 2$ and $G_{i, y} \ge 2$. Symmetrically, if $y \lt s - 1$ and $G_{i, y+1} = -1$, comparing $(i, y + 1)$ with $(i + 1, y)$ gives $a_{c-1} \le a_{i-1} \lt a_{i-1} + b_{y+1} \lt a_i + b_y$, again forcing $G_{i, y} \ge 2$.
  3. **Interior peak between zero dropouts:** If $y_1 \lt y_2$ are consecutive in $\widetilde{J}$ ($y_2 - y_1 \ge 2$) and $G_{i, y_1} = G_{i, y_2} = 0$, then $\mathrm{less}(i, y_1) = \mathrm{less}(i, y_2) = 1$. Since $a_{i-1} + b_{y_1 + 1} \gt a_{c_1 - 1}$ and $a_{i+1} + b_{y_2 - 1} \gt a_{c_2 - 1}$, neither can lie below $a_i + b_{y_1}$ or $a_i + b_{y_2}$, forcing $b_{y_1 + 1} - b_{y_1} \ge a_i - a_{i-1} \gt \sigma_i$ and $b_{y_2 - 1} - b_{y_2} \ge a_i - a_{i+1} \gt -\sigma_i$, where $\sigma_i = (a_{i+1} - a_{i-1})/2$. Thus the leftmost maximizer $y^* \in \mathrm{argmax}_{y_1 \le y \le y_2}(b_y - \sigma_i y)$ satisfies $y_1 \lt y^* \lt y_2$. At $y^*$, comparing $(i, y^*)$ with $(i - 1, y^* + 1)$ gives $a_i + b_{y^*} - (a_{i-1} + b_{y^* + 1}) \ge a_i - a_{i-1} - \sigma_i = a_i - (a_{i-1} + a_{i+1})/2 \gt 0$, so $\mathrm{less}(i, y^*) \ge 1$. If $\delta_{i + y^*}^C = 1$, then $G_{i, y^*} \ge 2(1) + 1 - 2 = +1$; if $\delta_{i + y^*}^C = 0$, then $c_{\min}(i + y^*) = \underline{c}(i + y^*) \le a_{i-1} \lt a_{i-1} + b_{y^* + 1} \lt a_i + b_{y^*}$, so $\mathrm{less}(i, y^*) \ge 2$ and $G_{i, y^*} \ge +2$.

  If $\widetilde{J} = \emptyset$ ($q = 0$ and $j_2 \le s - 2$), `rangeSum_ge_neg_one` gives $\sum_{j=j_1}^{j_2} G_{i, j} \ge -1$, proving (2). Otherwise write $\widetilde{J} = \{y_0 \lt y_1 \lt \dots \lt y_k\}$ ($k = q - 1$ if $j_2 \le s - 2$, and $k = q$ with $y_k = s - 1$ if $j_2 = s - 1$). Properties 1–3 supply all hypotheses of `bot_tail_nonneg`, `top_tail_nonneg`, `dropout_span_ge_two`, `defect_col_step_interior`, and `defect_col_step_top_boundary` in [IsolatedDefectsAndSingleArch.lean](../../proofs/planar-triangulation/IsolatedDefectsAndSingleArch.lean), yielding (2) in both boundary regimes.

Finally, the crossed consecutive-slice Brunn–Minkowski bound follows by applying (1) (or its grid transpose when $B$ supplies the isolated-defect hypothesis, exactly as in the crossed-endpoint corollary of [single-defect-and-slope-excess.md](single-defect-and-slope-excess.md)) separately on the left and right endpoint profiles via `row_bound_of_all_paths` in [RowPathComplete.lean](../../proofs/planar-triangulation/RowPathComplete.lean). $\square$

---

### Why naive single-vertical-step charging fails while the path sum stays positive

In Theorem 2 Case 2 of [single-defect-and-slope-excess.md](single-defect-and-slope-excess.md), a single negative column $c$ with $\tau_2^{(c)} \le \sigma_c$ and arch right contact $v_+^{(c)} \ge j_2^{(c)} + 2$ was compensated at the unique column $i^*$ where $p$ takes the vertical step $(i^*, v_+^{(c)} - 2) \to (i^*, v_+^{(c)} - 1)$. When $a$ has arbitrarily many isolated defects, charging every negative column $c$ to that single terminal vertical step **does not** cover their combined demand locally at column $i^*$:

**Proposition 1 (Exact Coprime Counterexample to Single-Step Column Charging).** Let $(r, s) = (14, 13)$ ($\gcd(14, 13) = 1$), define the isolated-defect profile $a \in \mathbb{R}^{15}$ ($D_A = 7$) and single-arch profile $b \in \mathbb{R}^{14}$ ($v_+ = 13$) by
$$
a_i = i^2 + 2\,\mathbf{1}[i \text{ odd},\; i \lt 14] \quad (0 \le i \le 14), \qquad b = (0, 1, 1000, \dots, 1000, 0),
$$
and let $p$ be the north/east path $(0, 0) \to (0, 1) \to (1, 1) \to \dots \to (12, 1) \to (12, 2) \to \dots \to (12, 11) \to (13, 11) \to (14, 11) \to (14, 12) \to (14, 13)$. Then:
1. Six isolated defect columns $c \in \{1, 3, 5, 7, 9, 11\}$ have negative column sum $S_{\mathrm{col}}(c) = G_{c, 1} = -1$, all with $\tau_2 = 0 \le 2c = \sigma_c$ and $v_+ = 13$, so all six charge the unique vertical step $(14, 11) \to (14, 12)$ in column $i^* = 14$ ($\mathrm{demand}(14) = 6$).
2. Column $14$ visits only two interior vertices $(14, 11)$ ($G_{14, 11} = 3$) and $(14, 12)$ ($G_{14, 12} = 2$), giving $\mathrm{surp}(14) = 5 \lt 6 = \mathrm{demand}(14)$. (More generally, at any $(r, s)$ along this path shape, $|S_{r+s-2}| \le 3$ and $|S_{r+s-1}| \le 2$ cap $\mathrm{surp}(r) \le 4 + 2 = 6$ boundedly while the demand grows as $\lfloor (r - 2)/2\rfloor$.)
3. Nevertheless, the six distinct pending contact anti-diagonals $k_c^+ = (c - 1) + 13 \in \{13, 15, 17, 19, 21, 23\}$ cross $p$ inside column $12$, producing $S_{\mathrm{col}}(12) = +132$ (together with $S_{\mathrm{col}}(13) = +3$ and $S_{\mathrm{col}}(14) = +5$), total path gain $\sum_{k=1}^{26} G_{i_k(p), j_k(p)} = +134 \gt 0$, and global minimum $+42 \gt 0$ across all $\binom{27}{14} = 20{,}058{,}300$ grid paths.

---

## 2. Equal-length single-arch profiles with adjacent defects

When both profiles contain adjacent defects, **all-path** nonnegativity ceases to hold even at $N = 3$:
- For $a = b = (0, 1, 2, 0)$ ($r = s = 3$, $J_A = J_B = \{0, 3\}$, $D_A = D_B = 2$), the monotone path `ENEENN` visits $(1, 0), (1, 1), (2, 1), (3, 1), (3, 2)$ with pointwise gains $0, -1, -1, 0, +1$, giving path sum $-1 \lt 0$. However, $(3, 1)$ lies outside the two-point Bresenham support $\{P_4^-\} = \{(2, 2)\}$ on even anti-diagonal $k = 4$, so `ENEENN` receives Bresenham weight $0$, while $(2, 2)$ has $G_{2, 2} = +2$ and $\Phi_{3, 3}(a, a) = 0$.

For **any** equal-length single-arch profiles $a, b \in \mathbb{R}^{N+1}$ ($J_A = J_B = \{0, N\}$, so $D_A = D_B = N - 1$), subtracting $a$'s chord slope from both profiles, shifting $a_0 = b_0 = 0$, and swapping $a \leftrightarrow b$ if needed puts $a_0 = a_N = b_0 = 0$, $b_N = \Delta \ge 0$, $a_i \gt 0$ ($1 \le i \lt N$), and $b_j \gt \frac{j}{N}\Delta \ge 0$ ($1 \le j \lt N$). Whether $\Delta = 0$ (shared slope $0$ with $U_1 = V_1 = \{0, N\}$, $E = |\{0, N, 2N\}| - 3 = 0$) or $\Delta \gt 0$ (distinct slopes $0 \lt \Delta/N$ with $J_C = \{0, N, 2N\}$, $E = 0$), Theorem 1 of [single-defect-and-slope-excess.md](single-defect-and-slope-excess.md) gives $\sum_{k=1}^{2N-1} \delta_k^C = 2N - 2$ and reduces $\Phi_{N, N}(a, b)$ identically to
$$
\Phi_{N, N}(a, b) = R(a, b) - 2(N - 1), \qquad R(a, b) := 2\sum_{m=1}^{N-1} \mathrm{less}(m, m) + \sum_{m=0}^{N-1}\big(\mathrm{less}(m + 1, m) + \mathrm{less}(m, m + 1)\big). \tag{3}
$$

**Theorem 2 (Nonlinear Monotone-Difference Single-Arch Envelope Theorem).** Let $N \ge 1$ and let $a, b \in \mathbb{R}^{N+1}$ be single-arch profiles ($J_A = J_B = \{0, N\}$, allowing arbitrary runs of $N - 1$ adjacent defects, unequal chord slopes, and arbitrary ties) such that the difference sequence $\phi_j := b_j - a_j$ is **monotone** (either $\phi_0 \le \phi_1 \le \dots \le \phi_N$ or $\phi_0 \ge \phi_1 \ge \dots \ge \phi_N$). Then
$$
\Phi_{N, N}(a, b) \;\ge\; \#\big\{0 \le m \lt N : b_{m+1} - a_{m+1} \ne b_m - a_m\big\} \;\ge\; 0. \tag{4}
$$
In particular, equality $\Phi_{N, N}(a, b) = 0$ holds on $a = b = (0, 1, \dots, N - 1, 0)$ and on all dyadic self-arches, while affine tilts $\phi_j = \lambda j$ ($\lambda \ne 0$) recover $\Phi_{N, N}(a, b) \ge N$.

*Proof.* By symmetry $\Phi_{N, N}(a, b) = \Phi_{N, N}(b, a)$, assume $\phi_0 \le \phi_1 \le \dots \le \phi_N$. Apply the ear-deletion procedure of [self-profile.md](self-profile.md) to the single arch $a$ on $[0, N]$, obtaining $N - 1$ chords $(j_t, i_t)$ ($0 \le j_t \lt i_t \le N$) with midpoints $k_t / 2 = (i_t + j_t)/2$ satisfying $a_{i_t} + a_{j_t} \lt 2 f_a(k_t / 2)$, where chords at the same midpoint $k/2$ are nested ($j_2 \le j_1 \lt i_1 \le i_2$) and satisfy $a_{i_2} + a_{j_2} \lt a_{i_1} + a_{j_1}$ in deletion order. Orient each chord as the candidate $w_t := a_{i_t} + b_{j_t} = a_{i_t} + a_{j_t} + \phi_{j_t} \in S_{k_t}$:
- If $k_t = 2m$ is even, then $j_t \lt m$ implies $\phi_{j_t} \le \phi_m$, so $a_{i_t} + b_{j_t} \lt 2 a_m + \phi_m = a_m + b_m$ (`monotone_diff_even_dom` in [IsolatedDefectsAndSingleArch.lean](../../proofs/planar-triangulation/IsolatedDefectsAndSingleArch.lean)).
- If $k_t = 2m + 1$ is odd, then $j_t \le m$ implies $\phi_{j_t} \le \phi_m \le \phi_{m+1}$, so $a_{i_t} + b_{j_t} \lt a_{m+1} + a_m + \phi_m = a_{m+1} + b_m \le a_m + b_{m+1}$ (`monotone_diff_odd_dom`), placing $w_t$ strictly below **both** central values on level $2m + 1$.
- If $(j_1, i_1)$ is deleted before $(j_2, i_2)$ at the same midpoint $k/2$, then $j_2 \le j_1$ gives $\phi_{j_2} \le \phi_{j_1}$ and hence $a_{i_2} + b_{j_2} \lt a_{i_1} + b_{j_1}$ (`monotone_diff_nested_order`), preserving strict distinctness among all chords on level $k$.

Thus these $N - 1$ oriented chord values contribute at least $2(N - 1)$ to $R(a, b)$. In addition, on every odd level $2m + 1$ with $\phi_m \lt \phi_{m+1}$, the lower central value $a_{m+1} + b_m$ is strictly less than $a_m + b_{m+1}$ and strictly exceeds every oriented chord value on level $2m + 1$, supplying $+1$ additional rank unit per strict jump of $\phi$. Substituting into (3) proves (4). $\square$

**Theorem 3 (Unconditional Pure-Positivity Staircase Bound through $N \le 4$ and Sum-Profile Obstruction).**
1. Let $1 \le N \le 4$ and let $a, b \in \mathbb{R}^{N+1}$ satisfy **only** $a_0 = a_N = b_0 = 0$, $b_N \ge 0$, and $a_1, \dots, a_{N-1} \gt 0$, $b_1, \dots, b_{N-1} \gt 0$ (no monotonicity assumption on $b - a$, arbitrary ties). Then both Bresenham staircases $\gamma_-, \gamma_+$ satisfy
   $$
   L(\gamma_-)(a, b) := \sum_{m=1}^{N-1} \mathrm{less}(m, m) + \sum_{m=0}^{N-1} \mathrm{less}(m + 1, m) \ge N - 1, \qquad L(\gamma_+)(a, b) \ge N - 1.
   $$
   In particular, $\Phi_{N, N}(a, b) = L(\gamma_-)(a, b) + L(\gamma_+)(a, b) - 2(N - 1) \ge 0$ unconditionally for **all** real single-arch pairs of length $N \le 4$.
2. One **cannot** deduce general single-arch $\Phi_{N, N}(a, b) \ge 0$ by comparing directly to the self-profile of $a + b$: at $N = 6$, the single-arch pair $a = (0, 2, 4, 2, 4, 2, 0)$ and $b = (0, 2, 4, 6, 4, 2, 0)$ satisfies $\Phi_{6, 6}(a, b) = 8 \lt 14 = \Phi_{6, 6}(a + b, a + b)$ ($R(a, b) - R(a + b, a + b) = -6$), even though $\Phi_{6, 6}(a, b) \gt 0$.

*Proof.* We verify both staircases directly for $1 \le N \le 4$:
- $N = 1$: $N - 1 = 0$.
- $N = 2$: On $k = 2$, $(2, 0) \in S_2$ has $a_2 + b_0 = 0 \lt a_1 + b_1$, so $\mathrm{less}(1, 1) \ge 1$.
- $N = 3$: On $k = 3$, $(3, 0) \in S_3$ has $0 \lt a_2 + b_1$ and $0 \lt a_1 + b_2$, giving $\mathrm{less}(2, 1) \ge 1$ and $\mathrm{less}(1, 2) \ge 1$. If $\mathrm{less}(1, 1) = \mathrm{less}(2, 2) = 0$, comparing $(1, 1)$ with $(2, 0) \in S_2$ gives $a_1 + b_1 \le a_2$, while comparing $(2, 2)$ with $(3, 1) \in S_4$ gives $a_2 + b_2 \le b_1$, contradicting $a_1, b_2 \gt 0$ (`pure_pos_N3_contradiction`). Hence $\mathrm{less}(1, 1) + \mathrm{less}(2, 2) \ge 1$, giving $L(\gamma_\pm) \ge 2$.
- $N = 4$: First, $(4, 0) \in S_4$ gives $\mathrm{less}(2, 2) \ge 1$. Moreover, on the odd levels of $\gamma_-$, $\mathrm{less}(2, 1)$ and $\mathrm{less}(3, 2)$ cannot both vanish (`pure_pos_N4_odd_contradiction`: comparing $(2, 1)$ with $(3, 0) \in S_3$ gives $a_2 + b_1 \le a_3$, and comparing $(3, 2)$ with $(4, 1) \in S_5$ gives $a_3 + b_2 \le b_1$, contradicting $a_2, b_2 \gt 0$), so $\mathrm{less}(2, 1) + \mathrm{less}(3, 2) \ge 1$. Symmetrically on the odd levels of $\gamma_+$, if $\mathrm{less}(1, 2) = \mathrm{less}(2, 3) = 0$, then $(0, 3) \in S_3$ gives $a_1 + b_2 \le b_3$ and $(4, 1) \in S_5$ gives $a_2 + b_3 \le b_1$, which forces $a_1 \lt b_1$ (`pure_pos_N4_gamma_plus_witness`) and hence $\mathrm{less}(0, 1) \ge 1$ via $(1, 0) \in S_1$; thus $\mathrm{less}(0, 1) + \mathrm{less}(1, 2) + \mathrm{less}(2, 3) \ge 1$ on $\gamma_+$ as well. Now if $\mathrm{less}(1, 1) + \mathrm{less}(3, 3) \ge 1$, adding $\mathrm{less}(2, 2) \ge 1$ and the odd-level unit gives $L(\gamma_\pm) \ge 3$. If instead $\mathrm{less}(1, 1) = \mathrm{less}(3, 3) = 0$, then $(2, 0) \in S_2$ gives $a_1 + b_1 \le a_2$ and $(4, 2) \in S_6$ gives $a_3 + b_3 \le b_2$, so `pure_pos_N4_diag_witness` exhibits $\min(a_1 + b_3, a_3 + b_1) \in (0, a_2 + b_2) \cap S_4$, upgrading $\mathrm{less}(2, 2) \ge 2$ and again yielding $L(\gamma_\pm) \ge 2 + 1 = 3$.

Direct evaluation verifies the $N = 6$ example in (2). $\square$

---

## 3. Verification scope

### Lean, written proofs and exact computations

1. **Formally verified in Lean 4:**
   - [IsolatedDefectsAndSingleArch.lean](../../proofs/planar-triangulation/IsolatedDefectsAndSingleArch.lean) (self-contained in core Lean 4; compiles with `lean -DwarningAsError=true` using only the standard axioms `[propext, Classical.choice, Quot.sound]`):
     - `bot_tail_nonneg`, `top_tail_nonneg`, and `dropout_span_ge_two`: the parity-split vertical-run and half-endpoint dropout-span inequalities under adjacent pair nonnegativity, neighbor upgrade, and interior peak existence.
     - `spanChain_sum_bound`, `defect_col_step_interior`, `defect_col_step_top_boundary`, and `potential_telescope_nonneg`: the arbitrary-$q$ dropout-chain induction and $K$-column potential telescoping proving $\sum G \ge 0$ on every open-strip zone.
     - `monotone_diff_even_dom`, `monotone_diff_odd_dom`, and `monotone_diff_nested_order`: the exact order implications for Theorem 2.
     - `pure_pos_N3_contradiction`, `pure_pos_N4_diag_witness`, `pure_pos_N4_odd_contradiction`, and `pure_pos_N4_gamma_plus_witness`: the linear arithmetic witness and contradiction lemmas for Theorem 3.
   - [RowPathComplete.lean](../../proofs/planar-triangulation/RowPathComplete.lean): `row_bound_of_all_paths`, verifying that nonnegativity along all north/east grid paths implies the Bresenham-weighted envelope inequality and consecutive-row step bound.
   - [SingleDefectPath.lean](../../proofs/planar-triangulation/SingleDefectPath.lean): `chain_coord_sum_bound` and single-defect path decomposition lemmas.
2. **Proved in the written note and replayed in Python ([check_isolated_and_single_arch.py](../../checks/planar-triangulation/check_isolated_and_single_arch.py)):**
   - Convex-hull contact geometry ($\underline{a}, \underline{b}, \underline{c} = \underline{a} \square \underline{b}$, slope-block contact decomposition, open-strip arch monotonicity, and existence of the interior maximizer $y^* \in \mathrm{argmax}_{[y_1, y_2]}(b_y - \sigma_i y)$), ear-deletion chord extraction on real sequences, and the geometric consecutive-slice transfer to $\tau(A + B)$.
   - Run `python3 -I checks/planar-triangulation/check_isolated_and_single_arch.py` from the repository root to replay $165{,}078$ exhaustive ternary pairs (including $45{,}198$ with $D_A \ge 2$) across unequal and coprime $(r, s)$, $1{,}100$ random fractional/signed/tied isolated-defect instances, the $(14, 13)$ single-step charging counterexample, the $(6, 5)$ crossed 2D consecutive-row geometric sumset, `ENEENN` on $(0, 1, 2, 0)$, $1{,}500$ nonlinear monotone-difference single-arch instances, exhaustive pure-positivity checks for $N \le 4$, and the $N = 6$ sum-profile counterexample.
