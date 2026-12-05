# Shared-slope contact excess, single-defect all-path bounds, and commensurable equality families

**Cole Dexter and Gemini 4 Carbon (Antigravity) · Technical note · December 2, 2026**

Let $r, s \ge 1$ be integers and $a = (a_0, \dots, a_r) \in \mathbb{R}^{r+1}$, $b = (b_0, \dots, b_s) \in \mathbb{R}^{s+1}$ be arbitrary real sequences, allowing collinear lower-hull contacts, shared lower-hull slopes, and repeated anti-diagonal sums. In [canonical-slice-and-envelope.md](canonical-slice-and-envelope.md), proving the consecutive-row directional Brunn–Minkowski bound $\tau(A + B) \ge (1 + s/r)\tau(A) + (1 + r/s)\tau(B)$ was reduced to showing $\Phi_{r,s}(a, b) \ge 0$, where $\underline{a}, \underline{b}$ are the lower convex envelopes of $a, b$, $\delta_i^A = \mathbf{1}[a_i \gt \underline{a}(i)]$, $\delta_j^B = \mathbf{1}[b_j \gt \underline{b}(j)]$, $S_k = \{a_i + b_j : 0 \le i \le r,\; 0 \le j \le s,\; i + j = k\}$ (as a set of distinct real values), $c_{\min}(k) = \min S_k$, $\underline{c} = \underline{a} \square \underline{b}$, $\delta_k^C = \mathbf{1}[c_{\min}(k) \gt \underline{c}(k)]$, and $\mathrm{less}(i, j) = |\{z \in S_{i+j} : z \lt a_i + b_j\}|$. Subsequent notes established $\Phi_{2, s} \ge 0$ for all $s \ge 1$ ([three-line-envelope.md](three-line-envelope.md)) and $\Phi_{N, N} \ge 0$ for affinely related profiles ([self-profile.md](self-profile.md), [sheared-profile.md](sheared-profile.md)).

Here we establish three general results across arbitrary row counts $(r, s)$ with all ties included:
1. An **exact slope-block contact decomposition** eliminating $\delta_k^C$ from $\Phi_{r,s}(a, b)$ at all $(r, s)$, closed-form two-point Bresenham anti-diagonal weights, and a global monotone-path contact witness bound covering every shared-slope contact excess.
2. An **all-path theorem for one-defect summands** ($D_A \le 1$ at **any** row $i_0 \in \{1, \dots, r-1\}$ and **any** row counts $r, s \ge 1$, without assuming $r = 2$ or $r \mid s$), proving $\sum_{k=1}^{r+s-1} G_{i_k(p), j_k(p)}(a, b) \ge 0$ along **every** monotone grid path $p$ and hence $\tau(A + B) \ge (1 + s/r)\tau(A) + (1 + r/s)\tau(B)$ whenever one summand misses at most one hull endpoint on each side across its $r + 1$ rows while the companion $B$ is arbitrary.
3. An **exact commensurable periodic-ramp equality family** $\Phi_{pd, qd}(a, b) = 0$ for all $p, q \ge 1$ and $d \ge 2$, local-to-global arch-rectangle gain monotonicity, the LP strong-duality characterization over the marginal polytope, and an explicit $(10, 10)$ counterexample refuting the NW/SE directional-minima cap.

The general two-sequence inequality $\Phi_{r,s}(a, b) \ge 0$ for arbitrary multi-defect runs on both sides remains open.

---

## 1. Universal shared-slope contact identity and two-point Bresenham reduction

Write $J_A = \{i \in \{0, \dots, r\} : a_i = \underline{a}(i)\}$, $J_B = \{j \in \{0, \dots, s\} : b_j = \underline{b}(j)\}$, and $J_C = \{k \in \{0, \dots, r + s\} : c_{\min}(k) = \underline{c}(k)\}$, so $D_A = \sum_{i=1}^{r-1} \delta_i^A = (r + 1) - |J_A|$ and $D_B = \sum_{j=1}^{s-1} \delta_j^B = (s + 1) - |J_B|$. Let $\sigma_1 \lt \sigma_2 \lt \dots \lt \sigma_M$ be the distinct slopes of the lower-hull edges of $\underline{a}$ and $\underline{b}$ in increasing order. For each $1 \le m \le M$, let
$$
U_m = \mathrm{argmin}_{0 \le i \le r}(a_i - \sigma_m i) \subseteq J_A, \qquad V_m = \mathrm{argmin}_{0 \le j \le s}(b_j - \sigma_m j) \subseteq J_B
$$
be the exposed contact sets on $\underline{a}$ and $\underline{b}$ (if $\underline{a}$ has no edge of slope $\sigma_m$, then $|U_m| = 1$ at the unique transition vertex between slopes $\lt \sigma_m$ and $\gt \sigma_m$). Set $i_{m-1} = \min U_m$, $i_m = \max U_m$, $j_{m-1} = \min V_m$, $j_m = \max V_m$, and $I_m^C = [i_{m-1} + j_{m-1},\; i_m + j_m]$.

**Theorem 1 (Slope-Block Contact Identity, Two-Point Bresenham Formula, and Contact Excess Bound).**
1. **Exact contact decomposition with arbitrary ties.** The intervals $I_1^C, \dots, I_M^C$ cover $[0, r + s]$, consecutive intervals intersect only at $i_m + j_m$, and on every block $1 \le m \le M$,
   $$
   J_C \cap I_m^C = U_m + V_m.
   $$
   Setting $E_m = |U_m + V_m| - (|U_m| + |V_m| - 1) \ge 0$ and $E = \sum_{m=1}^M E_m \ge 0$, one has $|J_C| = |J_A| + |J_B| - 1 + E$ and the universal identity
   $$
   \sum_{k=1}^{r+s-1} \delta_k^C = D_A + D_B - E. \tag{1}
   $$
2. **Closed-form two-point Bresenham anti-diagonal support.** Across the $2rs$ Bresenham paths $(a_{\mathrm{off}}, b_{\mathrm{off}}, \mathrm{tie}) \in \{0, \dots, s-1\} \times \{0, \dots, r-1\} \times \{0, 1\}$, each scheduled path depends only on $d = b_{\mathrm{off}} - a_{\mathrm{off}} \in [-(s - 1), r - 1]$ and $\mathrm{tie}$, occurring with trapezoidal multiplicity $N(d) = \min(r, s, r - d, s + d)$. For every $1 \le k \le r + s - 1$, put $i_k = \lfloor kr / (r + s)\rfloor$, $P_k^- = (i_k, k - i_k)$, and $P_k^+ = (i_k + 1, k - i_k - 1)$. Then $W_{\cdot, k-\cdot}$ vanishes outside $\{P_k^-, P_k^+\}$: if $(r + s) \mid kr$, then $W_{P_k^-} = 2rs$; otherwise, setting $\theta_k = (r + s)i_k - (k - 1)r$,
   $$
   W_{P_k^-} = \sum_{d = -(s-1)}^{\theta_k - 1} 2 N(d) + N(\theta_k), \qquad W_{P_k^+} = N(\theta_k) + \sum_{d = \theta_k + 1}^{r - 1} 2 N(d), \qquad W_{P_k^-} + W_{P_k^+} = 2rs.
   $$
   Writing $w_k^\pm = W_{P_k^\pm} / (2rs)$, substituting (1) into $\Phi_{r,s}(a, b)$ cancels $D_A + D_B$ identically:
   $$
   \Phi_{r,s}(a, b) = 2\sum_{k=1}^{r+s-1}\Big(w_k^-\,\mathrm{less}(P_k^-) + w_k^+\,\mathrm{less}(P_k^+)\Big) - \left(\frac{s}{r}\,D_A + \frac{r}{s}\,D_B + E\right). \tag{2}
   $$
3. **Global monotone-path contact bound.** Along **every** north/east grid path $p$ from $(0, 0)$ to $(r, s)$, at most $|J_A| + |J_B| - 1$ visited vertices belong to $J_A \times J_B$. Consequently, at least $E$ interior contact levels $k \in J_C \setminus \{0, r + s\}$ satisfy $(i_k(p), j_k(p)) \notin J_A \times J_B$ and hence $c_{\min}(k) = \underline{c}(k) \lt a_{i_k(p)} + b_{j_k(p)}$, contributing at least $+2E$ to $2\sum_{k=1}^{r+s-1} \mathrm{less}(i_k(p), j_k(p))$ (and thus at least $+2E$ to the Bresenham expectation in (2)).

*Proof.* On $I_m^C$, the infimal convolution $\underline{c} = \underline{a} \square \underline{b}$ is affine with supporting slope $\sigma_m$ and intercept $\mu_m^A + \mu_m^B$, where $\mu_m^A = \min_i (a_i - \sigma_m i)$ and $\mu_m^B = \min_j (b_j - \sigma_m j)$. For any $k \in I_m^C$ and $i + j = k$, $(a_i + b_j) - \sigma_m k = (a_i - \sigma_m i) + (b_j - \sigma_m j) \ge \mu_m^A + \mu_m^B$, with equality iff $i \in U_m$ and $j \in V_m$. Hence $c_{\min}(k) = \underline{c}(k)$ for $k \in I_m^C$ iff $k \in U_m + V_m$. Consecutive sets $U_m, U_{m+1}$ share only $i_m$, so $\sum_{m=1}^M (|U_m| - 1) = |J_A| - 1$, $\sum_{m=1}^M (|V_m| - 1) = |J_B| - 1$, and $\sum_{m=1}^M (|U_m + V_m| - 1) = |J_C| - 1$, proving $|J_C| = |J_A| + |J_B| - 1 + E$; since $0, r + s \in J_C$, $\sum_{k=1}^{r+s-1} \delta_k^C = (r + s - 1) - (|J_C| - 2) = D_A + D_B - E$.

For (2), on anti-diagonal $k$ the path has taken at least $i + 1$ horizontal steps iff horizontal tick $is + a_{\mathrm{off}}$ precedes vertical tick $(k - i - 1)r + b_{\mathrm{off}}$, i.e., $d = b_{\mathrm{off}} - a_{\mathrm{off}} \gt \theta_k(i) := (r + s)i - (k - 1)r$ (or $d \ge \theta_k(i)$ when $\mathrm{tie} = 0$). As $i$ increments by $1$, $\theta_k(i)$ jumps by $r + s$, while $d \in [-(s - 1), r - 1]$ has span $r + s - 2 \lt r + s$. Thus at most one threshold $\theta_k(i_k)$ meets $[-(s - 1), r - 1]$; checking $(k - 1)r - (s - 1) \le (r + s)i_k \le kr - 1$ identifies $i_k = \lfloor kr/(r + s)\rfloor$ when $(r + s) \nmid kr$, while if $(r + s) \mid kr$ then $\theta_k(i_k - 1) = -s \lt d \lt r = \theta_k(i_k)$ for all $d$, concentrating all $2rs$ paths on $P_k^-$.

For (3), the vertices of $p$ in $J_A \times J_B$ have strictly increasing index sums inside a $|J_A| \times |J_B|$ grid, so there are at most $|J_A| + |J_B| - 1$ such vertices (`chain_coord_sum_bound` in [SingleDefectPath.lean](../../proofs/planar-triangulation/SingleDefectPath.lean)), including $(0, 0)$ at $k = 0$ and $(r, s)$ at $k = r + s$. Among all $|J_C| = |J_A| + |J_B| - 1 + E$ contact levels, at least $E$ interior levels $k \in J_C \setminus \{0, r + s\}$ therefore satisfy $(i_k(p), j_k(p)) \notin J_A \times J_B$. At any such $k$, $a_{i_k(p)} + b_{j_k(p)} \gt \underline{a}(i_k(p)) + \underline{b}(j_k(p)) \ge \underline{c}(k) = c_{\min}(k) \in S_k$, giving $\mathrm{less}(i_k(p), j_k(p)) \ge 1$. $\square$

---

## 2. All-path theorem for a summand with at most one missed hull endpoint per side

Recall $G_{i,j} = 2\,\mathrm{less}(i, j) + \delta_{i+j}^C - \delta_i^A - \delta_j^B$ ($0 \lt i + j \lt r + s$). On any grid path $p = ((0,0) = (i_0, j_0), \dots, (i_{r+s}, j_{r+s}) = (r, s))$, telescoping step averages shows $\sum_{k=1}^{r+s-1} (\delta_{i_k}^A + \delta_{j_k}^B) = p.\mathrm{score}(\delta^A, \delta^B)$ in the sense of [RowPathComplete.lean](../../proofs/planar-triangulation/RowPathComplete.lean).

**Theorem 2 (Single-Defect All-Path Envelope and Consecutive-Slice Theorem).** Let $r, s \ge 1$ be **arbitrary** integers, let $a \in \mathbb{R}^{r+1}$ satisfy $D_A = \sum_{i=1}^{r-1} \delta_i^A \le 1$, and let $b \in \mathbb{R}^{s+1}$ be **arbitrary** (including arbitrary $D_B \le s - 1$ and all ties). Then **every** north/east monotone path $p$ from $(0, 0)$ to $(r, s)$ satisfies
$$
\sum_{k=1}^{r+s-1} G_{i_k(p),\, j_k(p)}(a, b) \ge 0. \tag{3}
$$
In particular, $\Phi_{r,s}(a, b) \ge 0$. Consequently, if finite noncollinear planar sets $A, B \subset \mathbb{R}^2$ occupy $r + 1$ and $s + 1$ consecutive equally spaced parallel lines, and $A$ misses at most one left hull-slice endpoint across its rows and at most one right hull-slice endpoint across its rows (at possibly different row indices), then for **every** such companion $B$,
$$
\tau(A + B) \ge \left(1 + \frac{s}{r}\right)\tau(A) + \left(1 + \frac{r}{s}\right)\tau(B) \ge \big(\sqrt{\tau(A)} + \sqrt{\tau(B)}\big)^2.
$$

*Proof.* By Theorem 2(3) of [canonical-slice-and-envelope.md](canonical-slice-and-envelope.md), $G_{i,j} \ge 0$ whenever $\delta_i^A = 0$ or $\delta_j^B = 0$ or $\delta_{i+j}^C = 0$. If $D_A = 0$, every $G_{i,j} \ge 0$ and (3) is immediate. Suppose $D_A = 1$, with the unique missed index at $i_0 \in \{1, \dots, r - 1\}$. Then $\delta_i^A = 0$ for all $i \ne i_0$ (in particular $G_{i,j} \ge 0$ for all $i \ne i_0$). Since $i_0 - 1, i_0 + 1 \in J_A$ and $a_{i_0} \gt \underline{a}(i_0)$, $\underline{a}$ is affine on $[i_0 - 1, i_0 + 1]$ with slope $\sigma_0 = (a_{i_0 + 1} - a_{i_0 - 1})/2$ and $\underline{a}(i_0) = (a_{i_0 - 1} + a_{i_0 + 1})/2 \lt a_{i_0}$, i.e., $2 a_{i_0} \gt a_{i_0 - 1} + a_{i_0 + 1}$. By equation (1) of [three-line-envelope.md](three-line-envelope.md), $G_{i_0, j} + G_{i_0, j + 1} \ge 0$ for all $0 \le j \lt s$.

Subtract $\sigma_0$ as a common linear slope from $a$ and $b$, and shift constants so that $a_{i_0 - 1} = a_{i_0 + 1} = 0$ and $a_{i_0} = t \gt 0$. Because $\underline{a} \equiv 0$ on $[i_0 - 1, i_0 + 1]$ and $\delta_i^A = 0$ for all $i \ne i_0$, convexity of $\underline{a}$ implies $a_i \ge 0$ for all $0 \le i \le r$ and $a_i = \underline{a}(i)$ for $i \ne i_0$, with $0 = a_{i_0 + 1} \le a_{i_0 + 2} \le \dots \le a_r$ nondecreasing to the right and $a_0 \ge \dots \ge a_{i_0 - 1} = 0$ nonincreasing to the left.

Along any monotone path $p$, the vertices in column $i_0$ form a contiguous vertical run $(i_0, j_1), (i_0, j_1 + 1), \dots, (i_0, j_2)$ ($0 \le j_1 \le j_2 \le s$). Let $S_{\mathrm{col}} = \sum_{j = j_1}^{j_2} G_{i_0, j}$ (dropping $(r, s)$ if $i_0$ were $r$, which here cannot occur since $i_0 \lt r$). If $j_2 - j_1 + 1$ is even, pairing adjacent terms gives $S_{\mathrm{col}} \ge 0$ (`rangeSum_even_of_adj_nonneg` in [SingleDefectPath.lean](../../proofs/planar-triangulation/SingleDefectPath.lean)). If $j_2 - j_1 + 1$ is odd and either $G_{i_0, j_1} \ge 0$ or $G_{i_0, j_2} \ge 0$, pairing the remaining even sub-run gives $S_{\mathrm{col}} \ge 0$ (`rangeSum_odd_ge_first`, `rangeSum_odd_ge_last`).

Assume finally that $j_2 - j_1 + 1$ is odd and $G_{i_0, j_1} = G_{i_0, j_2} = -1$, so $S_{\mathrm{col}} \ge -1$ and $0 \lt j_1 \le j_2 \lt s$ (as $\delta_0^B = \delta_s^B = 0$). Let $[u_-, u_+]$ and $[v_-, v_+]$ be the consecutive-contact intervals of $J_B$ bracketing $j_1$ and $j_2$, with lower-hull slopes $\tau_1$ and $\tau_2$. Convexity of $\underline{b}$ and $j_1 \le j_2$ yield $\tau_1 \le \tau_2$. Three exhaustive cases arise:

1. **Interior global minimum ($\tau_1 \lt 0 \lt \tau_2$).** Then $\underline{b}$ attains its global minimum at some contact $v^* \in J_B$ with $j_1 \lt v^* \lt j_2$, so $b_{v^*} = \min_{0 \le v \le s} b_v$ and $\delta_{v^*}^B = 0$. Hence $G_{i_0, v^*} \ge 0$. Moreover, $(i_0 - 1, v^*)$ on level $i_0 + v^* - 1$ and $(i_0 + 1, v^*)$ on level $i_0 + v^* + 1$ both attain $0 + b_{v^*} = \min a + \min b$, forcing $\delta_{i_0 + v^* - 1}^C = \delta_{i_0 + v^* + 1}^C = 0$ and therefore $G_{i_0, v^* - 1} \ge 0$ and $G_{i_0, v^* + 1} \ge 0$. Splitting $[j_1, j_2]$ at $v^*$ into two sub-runs of equal parity gives $S_{\mathrm{col}} \ge 0$ directly on column $i_0$ (`rangeSum_odd_split_at_contact`), contradicting $S_{\mathrm{col}} = -1$ (or directly certifying $\sum G \ge 0$).

2. **Nonpositive upper slope ($\tau_2 \le 0$).** For every integer $j \in [j_2, v_+ - 1] \subset (v_-, v_+)$, we have $\delta_j^B = 1$ and $b_{v_+} = \underline{b}(v_+) \le \underline{b}(j) \lt b_j$. Since $G_{i_0, j_2} = -1$, $(i_0, j_2)$ minimizes $S_{i_0 + j_2}$; comparing with $(i_0 - 1, j_2 + 1)$ gives $t + b_{j_2} \le 0 + b_{j_2 + 1}$, so $b_{j_2 + 1} \gt b_{j_2} \gt b_{v_+}$ and thus $v_+ \ge j_2 + 2$ (`suffix_gap_at_least_two`). After exiting $(i_0, j_2)$ to $(i_0 + 1, j_2)$, the suffix of $p$ to $(r, s)$ must visit some vertex $(i^*, v_+ - 1)$ at row $v_+ - 1$ with $i_0 + 1 \le i^* \le r$ (note $i^* + v_+ - 1 \le r + s - 1 \lt r + s$):
   - If $i^* \ge i_0 + 2$, then $i^* - 1 \ge i_0 + 1$, so $a_{i^* - 1} \le a_{i^*}$ while $b_{v_+} \lt b_{v_+ - 1}$. Hence $(i^* - 1, v_+) \in S_{i^* + v_+ - 1}$ satisfies $a_{i^* - 1} + b_{v_+} \lt a_{i^*} + b_{v_+ - 1}$ (`suffix_witness_far_col`), giving $\mathrm{less}(i^*, v_+ - 1) \ge 1$. Since $\delta_{i^*}^A = 0$ and $\delta_{v_+ - 1}^B = 1$, we obtain $G_{i^*, v_+ - 1} \ge 2(1) + 0 - 0 - 1 = +1$ (`gain_pos_of_less_pos`).
   - If $i^* = i_0 + 1$, then $p$ stayed in column $i_0 + 1$ from $j_2$ up to $v_+ - 1$; since $j_2 \le v_+ - 2$, $p$ visits $(i_0 + 1, v_+ - 2)$. Comparing with $(i_0 - 1, v_+) \in S_{i_0 + v_+ - 1}$ gives $a_{i_0 - 1} + b_{v_+} = b_{v_+} \lt b_{v_+ - 2} = a_{i_0 + 1} + b_{v_+ - 2}$ (`suffix_witness_adj_col`), hence $\mathrm{less}(i_0 + 1, v_+ - 2) \ge 1$ and $G_{i_0 + 1, v_+ - 2} \ge +1$.
   In both subcases the suffix of $p$ in columns $\gt i_0$ contains a vertex with $G \ge +1$ while all other vertices off column $i_0$ have $G \ge 0$, so the path sum is at least $(-1) + 1 = 0$ (`single_defect_path_total_nonneg`).

3. **Nonnegative lower slope ($\tau_1 \ge 0$).** Reversing both sequences via $\tilde{a}_i = a_{r - i}$, $\tilde{b}_j = b_{s - j}$ reverses $p$ and negates slopes ($\tilde{\tau}_2 = -\tau_1 \le 0$), reducing immediately to Case 2 on the prefix of $p$ in columns $\lt i_0$.

Applying (3) to `row_bound_of_all_paths` in [RowPathComplete.lean](../../proofs/planar-triangulation/RowPathComplete.lean) (or averaging over the $2rs$ Bresenham paths in Theorem 2(1) of [canonical-slice-and-envelope.md](canonical-slice-and-envelope.md)) yields $\Phi_{r,s}(a^-, b^-) \ge 0$ and $\Phi_{r,s}(-a^+, -b^+) \ge 0$, proving the consecutive-slice geometric bound. $\square$

---

### The two sides may use different summands

*Corollary and independent replay by Cole Dexter and GPT 6.2 Astra, from Cole Dexter and Gemini's Theorem 2 above.*

For each summand $X$, write $D_X^L,D_X^R$ for the numbers of intermediate rows missing their left and right hull-slice endpoints. Suppose $A,B$ have consecutive nonempty rows of common spacing, and
$$
 \min(D_A^L,D_B^L)\le1,\qquad \min(D_A^R,D_B^R)\le1.
$$
Then the directional bound of Theorem 2 holds. To see this, fix a monotone path. On the left, apply (3) to the two sequences of row minima. If $B$ supplies the hypothesis, transpose the path and swap the sequences. Transposing preserves each visited antidiagonal, the set of ordinate sums, and hence the net gain. Apply the same argument on the right to the negatives of the two row maxima. Both gains are nonnegative on the original path, so their sum can be used in the same consecutive-row estimate.

For an example, take all integer sites between the following endpoints on rows numbered from zero.

| Summand | Left endpoints | Right endpoints |
|---|---|---|
| $A$ | $0,1,0,0,0$ | $5,4,4,4,5$ |
| $B$ | $0,1,1,1,1,0$ | $6,6,6,5,6,6$ |

Here $(D_A^L,D_B^L,D_A^R,D_B^R)=(1,4,3,1)$. The minimum path gains on the left and right are 3 and 2. The triangulation counts of $A,B,A+B$ are 36, 55 and 194, respectively, giving $194\ge(9/4)36+(9/5)55=180$. The independent standard-library checker enumerates the 126 paths and constructs the physical sumset. [Exact example replay](../../checks/planar-triangulation/check_crossed_endpoints.py)

---

## 3. Commensurable equality families, LP duality, and refutation of directional-minima caps

**Theorem 3 (Periodic Ramp Equality, Arch Monotonicity, Marginal Duality, and Cap Counterexample).**
1. **Exact commensurable periodic-ramp equality.** For every integer $d \ge 2$ and all $p, q \ge 1$, set $r = pd$, $s = qd$, and define the periodic ramp sequences $a \in \mathbb{R}^{r+1}, b \in \mathbb{R}^{s+1}$ by $a_i = i \bmod d$ ($0 \le i \lt pd$), $a_{pd} = 0$, and $b_j = j \bmod d$ ($0 \le j \lt qd$), $b_{qd} = 0$. Then $D_A = p(d - 1)$, $D_B = q(d - 1)$, and $\Phi_{pd, qd}(a, b) = 0$ identically.
2. **Local-to-global gain monotonicity on arch rectangles.** For any sequences $a \in \mathbb{R}^{r+1}, b \in \mathbb{R}^{s+1}$, let $i_{u-1} \lt i_u$ be consecutive indices in $J_A$ ($r_u = i_u - i_{u-1}$) and $j_{v-1} \lt j_v$ be consecutive indices in $J_B$ ($s_v = j_v - j_{v-1}$), with restricted single-arch subprofiles $a^{(u)} = a|_{[i_{u-1}, i_u]}$ and $b^{(v)} = b|_{[j_{v-1}, j_v]}$. Then for every $(\tilde{i}, \tilde{j}) \in \{0, \dots, r_u\} \times \{0, \dots, s_v\}$ with $0 \lt \tilde{i} + \tilde{j} \lt r_u + s_v$,
   $$
   G_{i_{u-1} + \tilde{i},\; j_{v-1} + \tilde{j}}(a, b) \ge G_{\tilde{i}, \tilde{j}}\big(a^{(u)}, b^{(v)}\big).
   $$
3. **Marginal-polytope LP duality.** Let $\mathcal{M}(r, s)$ be the polytope of probability distributions $\mu$ on north/east grid paths $p$ from $(0, 0)$ to $(r, s)$ having the step marginals $\mathbb{E}_\mu[\mathrm{vs}_i(p)] = \frac{s}{r}\,\mathrm{weight}(r, i)$ ($0 \le i \le r$) and $\mathbb{E}_\mu[\mathrm{hs}_j(p)] = \frac{r}{s}\,\mathrm{weight}(s, j)$ ($0 \le j \le s$) of [RowPathComplete.lean](../../proofs/planar-triangulation/RowPathComplete.lean). By LP strong duality, $\min_{\mu \in \mathcal{M}(r, s)} \mathbb{E}_\mu[\sum_{k=1}^{r+s-1} G_{i_k(p), j_k(p)}] \ge 0$ holds iff there exist redistributed real profiles $u \in \mathbb{R}^{r+1}, v \in \mathbb{R}^{s+1}$ with $\mathrm{trap}(u, r) = D_A$ and $\mathrm{trap}(v, s) = D_B$ such that every monotone path $p$ satisfies $p.\mathrm{score}(u, v) \le \sum_{k=1}^{r+s-1} \delta_k^C + 2\sum_{k=1}^{r+s-1} \mathrm{less}(i_k(p), j_k(p))$. On $(r, s) = (4, 6)$ with $a = (0, 1, 2, 3, 0)$ and $b = (0, 1, 2, 3, 0, 5, 8)$, restricting to $u_0 = u_r = v_0 = v_s = 0$ fails with optimal slack $-2/5$, whereas allowing boundary weights succeeds with $u = (0, 2/3, 4/3, 4/3, -2/3)$ and $v = (0, 2/3, 4/3, 2, 0, 0, 0)$.
4. **Refutation of the NW/SE directional-minima cap.** Consider replacing $\mathrm{less}(i, j)$ by the count of distinct strictly smaller values among the two directional minima $m_L(i, j) = \min_{i' \lt i}(a_{i'} + b_{k-i'})$ and $m_R(i, j) = \min_{i' \gt i}(a_{i'} + b_{k-i'})$. On $(r, s) = (10, 10)$, the symmetric dyadic tent
   $$
   a = b = (0, 1, 3, 7, 15, 31, 15, 7, 3, 1, 0)
   $$
   has $D_A = D_B = 9$, $\sum_{k=1}^{19} \delta_k^C = 18$, and true functional $\Phi_{10, 10}(a, a) = +28 \gt 0$, because five nested ear-deletion chords accumulate at the central anti-diagonal $k = 10$ ($\mathrm{less}(5, 5) = 5$). By symmetry $m_L = m_R$ on all active levels $k \in \{7, \dots, 13\}$, so the NW/SE directional-minima cap evaluates to $18 + 2 \cdot 7 - 36 = -4 \lt 0$, refuting that cap at large row counts.

*Proof sketch.* For (1), writing $i = ud + \alpha(i)$ and $j = vd + \beta(j)$ (with $u = p, \alpha = 0$ at $i = pd$ and $v = q, \beta = 0$ at $j = qd$), one has $c_{\min}(k) = k \bmod d$ for every $1 \le k \le (p + q)d - 1$ and $\mathrm{less}(i, j) = \mathbf{1}[\alpha(i) + \beta(j) \ge d] = \lfloor (i + j)/d\rfloor - (u(i) + v(j))$. Summing $\sum_{k=0}^{(p+q)d - 1} (\lfloor k/d\rfloor - u(i_k) - v(j_k))$ over the $2rs$ Bresenham paths via `eventSum_initial` in [RowPathComplete.lean](../../proofs/planar-triangulation/RowPathComplete.lean) gives expected sum $(p + q)(d - 1)/2$, cancelling $(p + q)(d - 1)$ in (2) with $E = 0$.

For (2), $\delta_{i_{u-1} + \tilde{i}}^A = \delta_{\tilde{i}}^{a^{(u)}}$, $\delta_{j_{v-1} + \tilde{j}}^B = \delta_{\tilde{j}}^{b^{(v)}}$, and $S_{\tilde{k}}^{(u,v)} \subseteq S_k$ ($\tilde{k} = \tilde{i} + \tilde{j}, k = i + j$). If $\delta_k^C = 0$ while $\delta_{\tilde{k}}^{C^{(u,v)}} = 1$, then $c_{\min}(k) = \underline{c}(k) \le \underline{c}^{(u,v)}(\tilde{k}) \lt \min S_{\tilde{k}}^{(u,v)}$, supplying an extra element in $S_k \setminus S_{\tilde{k}}^{(u,v)}$ strictly below $a_i + b_j$ and increasing $2\,\mathrm{less} + \delta^C$ by at least $+1$.

For (3), shifting dual multipliers $(\lambda^V, \lambda^H)$ for the marginal constraints by constants leaves $\sum_i \lambda_i^V (\frac{s}{r}\mathrm{weight}(r,i) - \mathrm{vs}_i(p))$ invariant because $\sum_i \mathrm{vs}_i(p) = s = \frac{s}{r}\sum_i \mathrm{weight}(r,i)$; normalizing $\mathrm{trap}(\lambda^V, r) = \mathrm{trap}(\lambda^H, s) = 0$ and setting $u = \delta^A + \lambda^V$, $v = \delta^B + \lambda^H$ identifies the dual objective with $\min_p (\sum \delta_k^C + 2\sum \mathrm{less} - p.\mathrm{score}(u, v))$. Direct evaluation verifies the $(4, 6)$ and $(10, 10)$ examples. $\square$

---

## Verification

- **Lean 4 formalization:** Run `lean -DwarningAsError=true proofs/planar-triangulation/SingleDefectPath.lean` from the repository root (self-contained in core Lean 4; verifies the even/odd run decompositions, the global-minimum split lemma, the suffix witness inequalities, and the monotone subgrid chain bound using only standard axioms).
- **Standalone Python replay:** Run `python3 -I checks/planar-triangulation/check_single_defect_and_excess.py` from the repository root (verifies Theorems 1–3 across exhaustive ternary sequences, signed random/tied sequences, the coprime $(4, 5)$ 2D geometric example, commensurable periodic ramps, LP dual certificates, and the $(10, 10)$ tent counterexample).
