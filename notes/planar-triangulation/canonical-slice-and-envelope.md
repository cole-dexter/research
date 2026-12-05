# Directional mixed areas, canonical slices, and the one-sided envelope reduction

**Cole Dexter and Gemini 4 Carbon (Antigravity) · Technical note · December 2, 2026**

Let $A, B \subset \mathbb{R}^2$ be finite noncollinear planar point sets and $\tau(X) = 2|X| - |X \cap \partial\mathrm{conv}(X)| - 2 = |X| + I(X) - 2$. In the [parallel-slice note](../arxiv-1812.04117.md), slicing perpendicular to a direction $u \in S^1$ in which $A$ and $B$ occupy $r_u + 1$ and $s_u + 1$ parallel lines gives
$$
\tau(A + B) \ge \left(1 + \frac{s_u}{r_u}\right)\tau(A) + \left(1 + \frac{r_u}{s_u}\right)\tau(B) \ge \big(\sqrt{\tau(A)} + \sqrt{\tau(B)}\big)^2
$$
whenever no intermediate row of $A$ and intermediate row of $B$ miss the same hull-slice endpoint. The result below reduces the directional estimate at consecutive heights to two scalar profile inequalities. The original triangulation conjecture has a separate [convex-layer proof](../../papers/planar-triangulation-inequality.md). [Original conjecture](https://doi.org/10.1007/s00454-019-00131-9)

## 1. Directional mixed area for convex bodies

The continuous inequality is a form of Bonnesen’s inequality. Its measurable-set projection formulation appears in Grynkiewicz and Serra, Theorem 2.2. We give the slice proof to specify the normalization. [Earlier projection theorem](https://arxiv.org/pdf/0710.3127#page=8)

For a compact convex body $K \subset \mathbb{R}^2$ and a unit vector $u \in S^1$, write $w_u(K) = \max_{x \in K}\langle u, x\rangle - \min_{x \in K}\langle u, x\rangle$ for its width in direction $u$, and write $V(P, Q) = \frac{1}{2}\big(\mathrm{area}(P + Q) - \mathrm{area}(P) - \mathrm{area}(Q)\big)$ for the planar mixed area.

**Theorem 1.** For every pair of compact convex bodies $P, Q \subset \mathbb{R}^2$ with positive area and **every** direction $u \in S^1$,
$$
\mathrm{area}(P + Q) \ge \left(1 + \frac{w_u(Q)}{w_u(P)}\right)\mathrm{area}(P) + \left(1 + \frac{w_u(P)}{w_u(Q)}\right)\mathrm{area}(Q),
$$
or equivalently $\frac{w_u(Q)}{w_u(P)}\mathrm{area}(P) + \frac{w_u(P)}{w_u(Q)}\mathrm{area}(Q) \le 2 V(P, Q)$.

*Proof.* Apply the same rotation and independent translations to $P$ and $Q$ so that $u = (0, 1)$ and the vertical projections of $P$ and $Q$ are $[0, R]$ and $[0, S]$, where $R = w_u(P) \gt 0$ and $S = w_u(Q) \gt 0$. Let $\ell_K(y)$ denote the 1D length of the horizontal slice $K \cap (\mathbb{R} \times \{y\})$. For each $y \in [0, R]$, the sum slice at height $z(y) = (1 + S/R)y \in [0, R + S]$ contains $\big(P \cap (\mathbb{R} \times \{y\})\big) + \big(Q \cap (\mathbb{R} \times \{(S/R)y\})\big)$, so $\ell_{P+Q}(z(y)) \ge \ell_P(y) + \ell_Q((S/R)y)$. Substituting $z = (1 + S/R)y$ into Fubini's theorem gives
$$
\mathrm{area}(P + Q) = \int_0^{R+S} \ell_{P+Q}(z)\,dz
\ge \left(1 + \frac{S}{R}\right)\int_0^R \ell_P(y)\,dy + \left(1 + \frac{S}{R}\right)\int_0^R \ell_Q\!\left(\frac{S}{R}y\right)dy
= \left(1 + \frac{S}{R}\right)\mathrm{area}(P) + \left(1 + \frac{R}{S}\right)\mathrm{area}(Q). \qquad \square
$$

**Saturated lattice consequence.** Let $A = P \cap \Lambda$ and $B = Q \cap \Lambda$ be saturated lattice polygons in a common planar lattice $\Lambda$ such that $A + B = (P + Q) \cap \Lambda$ (no missing interior lattice sums). Pick's theorem gives $\tau(A) = 2\,\mathrm{area}_\Lambda(P)$, $\tau(B) = 2\,\mathrm{area}_\Lambda(Q)$, and $\tau(A + B) = 2\,\mathrm{area}_\Lambda(P + Q)$. Consequently, in **every** primitive dual direction $u \in \Lambda^*_{\mathrm{prim}}$ that has no skipped integer levels on $A$ or $B$ (so $r_u(A) = W_u(P)$ and $s_u(B) = W_u(Q)$), the discrete directional inequality $\tau(A + B) \ge (1 + s_u/r_u)\tau(A) + (1 + r_u/s_u)\tau(B)$ holds unconditionally, regardless of how many intermediate rows miss hull endpoints.

## 2. A direction with skipped rows

**A preselected direction can fail the discrete row-ratio bound.** Let $P = \mathrm{conv}\{(0,0), (1,0), (2,5)\}$, $B = P \cap \mathbb{Z}^2 = \{(0,0), (1,0), (1,1), (1,2), (2,5)\}$, and $A = 2P \cap \mathbb{Z}^2$. Here $\tau(B) = 5$, $\tau(A) = 20$, and $\tau(A + B) = \tau(3P \cap \mathbb{Z}^2) = 45 = (\sqrt{20} + \sqrt{5})^2$. Along $u = (0, 1)$, $B$ omits heights $y \in \{3, 4\}$ ($s_u = 3$) while $A$ omits only $\{8, 9\}$ ($r_u = 8$), yielding
   $$
   \left(1 + \frac{3}{8}\right)\cdot 20 + \left(1 + \frac{8}{3}\right)\cdot 5 = 45 + \frac{5}{6} \gt 45 = \tau(A + B).
   $$
   By contrast, along the direction $u^* = (1, 0)$, neither $A$ nor $B$ skips a column ($r_{u^*} = 4, s_{u^*} = 2$), attaining exact equality $30 + 15 = 45$.

## 3. Decoupling consecutive-height slices into a one-sided 1D envelope lemma

Suppose $A$ and $B$ occupy consecutive parallel lines of equal spacing $\delta \gt 0$ in direction $u$: after rotation, scaling, and translation, $A = \bigsqcup_{i=0}^r (A_i \times \{i\})$ and $B = \bigsqcup_{j=0}^s (B_j \times \{j\})$ with $r, s \ge 1$. Write $u_i = |A_i| - 1$, $a_i^- = \min A_i$, $a_i^+ = \max A_i$, and let $\underline{a} : [0, r] \to \mathbb{R}$ and $\overline{a} : [0, r] \to \mathbb{R}$ be the lower convex and upper concave envelopes of $(a_i^-)$ and $(a_i^+)$, with missing-side indicators $\delta_i^L(A) = \mathbf{1}[a_i^- \gt \underline{a}(i)]$ and $\delta_i^R(A) = \mathbf{1}[a_i^+ \lt \overline{a}(i)]$ ($\delta_0 = \delta_r = 0$). Define $v_j, b_j^\pm, \underline{b}, \overline{b}, \delta_j^{L,R}(B)$ similarly on $[0, s]$, and $w_k = |C_k| - 1, c_k^\pm, \underline{c} = \underline{a} \square \underline{b}, \overline{c}, \delta_k^{L,R}(C)$ on $C = A + B$ ($0 \le k \le r + s$).

**Theorem 2 (Decoupling and Pointwise Deficit Classification).**
1. For every $(i, j) \in \{0, \dots, r\} \times \{0, \dots, s\}$ with $0 \lt k = i + j \lt r + s$, set $S_k^L = \{a_{i'}^- + b_{j'}^- : i' + j' = k\}$ and $\mathrm{less}_L(i, j) = |\{z \in S_k^L : z \lt a_i^- + b_j^-\}|$, and define $\mathrm{more}_R(i, j)$ symmetrically from $(a_i^+, b_j^+)$. Then
   $$
   2 w_k + \delta_k^L(C) + \delta_k^R(C) \ge 2(u_i + v_j) + \big(2\,\mathrm{less}_L(i, j) + \delta_k^L(C)\big) + \big(2\,\mathrm{more}_R(i, j) + \delta_k^R(C)\big).
   $$
   In particular, if every pair of real sequences $a \in \mathbb{R}^{r+1}, b \in \mathbb{R}^{s+1}$ satisfies the one-sided Bresenham inequality
   $$
   \Phi_{r,s}(a, b) := \sum_{k=1}^{r+s-1} \delta_k^C + 2\sum_{\substack{0 \le i \le r,\, 0 \le j \le s \\ 0 \lt i+j \lt r+s}} \frac{W_{i,j}}{2rs}\,\mathrm{less}(i, j) - \left(1 + \frac{s}{r}\right)\sum_{i=1}^{r-1}\delta_i^A - \left(1 + \frac{r}{s}\right)\sum_{j=1}^{s-1}\delta_j^B \ge 0, \tag{1}
   $$
   where $W_{i,j} \in \mathbb{Z}_{\ge 0}$ counts visits to $(i, j)$ across the $2rs$ Bresenham paths of [arxiv-1812.04117.md](../arxiv-1812.04117.md), then $\tau(A + B) \ge (1 + s/r)\tau(A) + (1 + r/s)\tau(B)$ holds unconditionally for all consecutive-height pairs $(A, B)$ of lengths $r + 1, s + 1$.
2. The integer weights satisfy central reflection symmetry $W_{r-i, s-j} = W_{i, j}$ and vanish outside the diagonal band $|is - jr| \lt r + s$.
3. Define the pointwise net gain $G_{i,j} = 2\,\mathrm{less}(i, j) + \delta_{i+j}^C - \delta_i^A - \delta_j^B$ ($0 \lt i + j \lt r + s$), so $\Phi_{r,s}(a, b) = \sum_{0 \lt i+j \lt r+s} \frac{W_{i,j}}{2rs} G_{i,j}$. Then $G_{i,j} \ge -1$ everywhere, $G_{i,j} \ge 0$ whenever $\delta_{i+j}^C = 0$, and $G_{i,j} = -1$ **if and only if**
   $$
   \delta_i^A = 1,\qquad \delta_j^B = 1,\qquad \delta_{i+j}^C = 1,\qquad\text{and}\qquad a_i + b_j = \min_{i'+j'=i+j}(a_{i'} + b_{j'}).
   $$
4. For $r = s = N \ge 2$, equality $\Phi_{N,N}(a, b) = 0$ with $\sum \delta_i^A = \sum \delta_j^B = N - 1$ is attained by the dyadic arch $a = b = (0, 1, 3, 7, \dots, 2^{N-1}-1, 0)$, where $G_{m,m} = -1$ for $1 \le m \lt N/2$ is balanced exactly by $G_{N-m, N-m} = +1$ under $W_{N-i, N-j} = W_{i, j}$.

*Proof.* Partition $C_k$ into $C_k \cap (-\infty, a_i^- + b_j^-)$, $C_k \cap [a_i^- + b_j^-, a_i^+ + b_j^+] \supseteq A_i + B_j$, and $C_k \cap (a_i^+ + b_j^+, \infty)$. These three subsets are pairwise disjoint and have sizes at least $\mathrm{less}_L(i, j)$, $u_i + v_j + 1$, and $\mathrm{more}_R(i, j)$, proving the row inequality in (1); averaging over the $2rs$ Bresenham paths yields $\mathbb{E}[2Q] = (1 + s/r)(2T_A) + (1 + r/s)(2T_B)$ together with $\Phi_{r,s}(a^-, b^-) + \Phi_{r,s}(-a^+, -b^+)$. Reversing the Bresenham offsets $(a_{\mathrm{off}}, b_{\mathrm{off}}, \mathrm{tie}) \mapsto (s - 1 - a_{\mathrm{off}}, r - 1 - b_{\mathrm{off}}, 1 - \mathrm{tie})$ reverses step order and proves $W_{r-i, s-j} = W_{i, j}$. Finally, if $\delta_k^C = 0$, let $(i', j')$ attain $c_{\min}(k) = a_{i'} + b_{j'}$. Infimal convolution gives $\underline{c}(k) \le \underline{a}(i') + \underline{b}(j') \le a_{i'} + b_{j'} = \underline{c}(k)$. Whenever $\delta_i^A + \delta_j^B \ge 1$, one has $a_i + b_j \gt \underline{a}(i) + \underline{b}(j) \ge \underline{c}(k) = a_{i'} + b_{j'}$, so $\mathrm{less}(i, j) \ge 1$ and $G_{i,j} \ge 2 - (\delta_i^A + \delta_j^B) \ge 0$. When $\delta_k^C = 1$, $G_{i,j} = 2\,\mathrm{less}(i, j) + 1 - \delta_i^A - \delta_j^B \ge -1$, with equality $-1$ iff $\delta_i^A = \delta_j^B = 1$ and $\mathrm{less}(i, j) = 0$. The [dyadic-arch calculation](two-level-envelope.md) gives $\Phi_{N,N}(a, a) = 0$ on $a_m = 2^m - 1$ ($1 \le m \le N - 1$), $a_0 = a_N = 0$. $\square$

## Reproduction

Run the standalone standard-library check from the repository root:

```sh
python3 -I checks/planar-triangulation/check_canonical_slice.py
```
