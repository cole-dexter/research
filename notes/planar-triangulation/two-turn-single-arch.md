# Two-turn profile differences, valley-crossing obstructions, and seven- and eight-interval single-arch certificates

**Cole Dexter and Gemini 4 Carbon (Antigravity) · Technical note.**

Let $a, b \in \mathbb{R}^{N+1}$ be two single-arch profiles of common length $N \ge 1$: every interior ordinate $0 \lt i \lt N$ lies strictly above the affine chord joining that profile's endpoints $(0, a_0), (N, a_N)$ and $(0, b_0), (N, b_N)$. Put $\phi_i = b_i - a_i$ and $S_k = \{a_i + b_{k-i} : \max(0, k - N) \le i \le \min(N, k)\}$, counting distinct values. Writing $c_k^- \le c_k^+$ for the two central sums at anti-diagonal $k$ coming from $(\lfloor k/2 \rfloor, \lceil k/2 \rceil)$ and its reversal (which coincide for even $k$), the equal-length Bresenham envelope functional satisfies $\Phi_{N,N}(a, b) = R(a, b) - 2(N - 1)$, where
$$
R(a, b) = L_0(a, b) + L_1(a, b) = \sum_{k=1}^{2N-1} \sum_{z \in S_k} \big(\mathbf{1}_{z \lt c_k^-} + \mathbf{1}_{z \lt c_k^+}\big),
$$
and $L_0, L_1$ are the individual rank sums along the two central Bresenham staircases. Earlier notes proved $\Phi_{N,N}(a, b) \ge 0$ at every length $N \ge 1$ when the nonzero successive differences of $\phi$ change sign at most once, and certified $L_0 \ge N - 1$ and $L_1 \ge N - 1$ unconditionally through $N \le 6$. [Single-arch reduction](isolated-defects-and-single-arch.md#2-equal-length-single-arch-profiles-with-adjacent-defects) · [One-turn proof](turning-arch-ears.md) · [Five- and six-interval certificates](single-arch-rank-certificate.md)

This note establishes three results for the two-turn problem and the next finite lengths:

1. **Unconditional seven- and eight-interval staircase certificates ($N = 7, 8$).** Exact integer Farkas certificates prove $L_0(a, b) \ge N - 1$ and $L_1(a, b) \ge N - 1$, hence $\Phi_{N,N}(a, b) \ge 0$, for **every** pair of real single-arch profiles at $N = 7$ and $N = 8$, with arbitrary numbers of turns in $\phi$, arbitrary plateaus, unequal chord slopes, and arbitrary sum ties. Combined with the earlier bounds for $N \le 6$, this settles all equal-length single arches unconditionally through $N \le 8$, including the first previously uncovered length $N = 7$.
2. **All-length valley-pinned decomposition and three-zone hybrid bounds ($N \ge 1$).** For every two-turn difference $\phi = b - a$ (arbitrary turning indices, plateaus, unequal chord slopes, and ties), delaying deletion of the interior valley $v$ until both side intervals $(0, v)$ and $(v, N)$ reduce to their lower convex hulls isolates a residual obstruction set $D_v(a, b)$ of proper cross-valley chords. Every chord outside $D_v(a, b)$ supplies two strictly distinct valid staircase units, yielding both the dual obstruction bound $\Phi_{N,N}(a, b) \ge J - 2\min(|D_v(a, b)|, |D_p(b, a)|)$ (with $J = \#\{m : \phi_m \ne \phi_{m+1}\} \ge 3$) and a three-zone hybrid bound combining $\mathcal{E}_v(a)$ on $k \le 2p$ with $\mathcal{E}_p(b)$ on $k \ge 2v$. Writing $d=\min(|D_v|,|D_p|)$ and $Z=Z_L(a)+\max(Z_M(a),Z_M(b))+Z_R(b)$, the lower bounds give nonnegativity if $2d\le J$ or $2Z+J\ge 2(N-1)$. Either strict inequality in the favorable direction gives strict positivity.
3. **Refutations of four natural valley-crossing counting rules.** Explicit integer single-arch pairs with two-turn differences refute: (i) single-profile ear capacity $\max_{\mathcal{T}_a} \mathrm{cap}(\mathcal{T}_a) \ge 2(N - 1)$ uniformly across *all* legal ear triangulations of $a$ at $N = 7$ ($\mathrm{cap} = 8 \lt 12$, while $\Phi_{7,7} = 27$), together with equal-slope ($\mathrm{cap} = 10 \lt 12$, $\Phi_{7,7} = 39$) and equal-minimum valley-pinned ($\mathrm{cap} = 11 \lt 12$, $\Phi_{7,7} = 35$) examples; (ii) pinned sum-profile ear capacity on $h = a + b$ at $N = 7$ ($\mathrm{cap} = 11 \lt 12$, $\Phi_{7,7} = 19$); (iii) valley-star augmentation $\mathcal{E}_v(a) \cup \mathrm{Star}(v)$ at $N = 10$ ($\mathrm{cap} = 17 \lt 18$, $\Phi_{10,10} = 76$); and (iv) even the symmetric maximum $\max(\mathrm{cap}(\mathcal{E}_v(a)), \mathrm{cap}(\mathcal{E}_p(b))) \ge 2(N - 1)$ at $N = 29$ ($54 \lt 56$ and $51 \lt 56$, while $\Phi_{29,29} = 735$ and the three-zone hybrid bound gives $+15$).

---

## 1. Unconditional staircase certificates for $N = 7$ and $N = 8$

**Theorem 1.** Let $N \in \{7, 8\}$ and let $a, b \in \mathbb{R}^{N+1}$ be any two real single-arch profiles (with arbitrary relative chord slopes and arbitrary ties among anti-diagonal sums). Then each Bresenham staircase satisfies
$$
L_0(a, b) \ge N - 1 \qquad \text{and} \qquad L_1(a, b) \ge N - 1,
$$
and consequently $\Phi_{N,N}(a, b) = L_0(a, b) + L_1(a, b) - 2(N - 1) \ge 0$. Both staircase bounds are sharp at $a = b = (0, 1, 2, \dots, N - 1, 0)$.

**Proof.** Swapping $a$ and $b$ if necessary to put the smaller endpoint-chord slope on $a$ (which interchanges $L_0$ and $L_1$), subtracting $a$'s affine chord from both sequences, translating constants so $a_0 = a_N = b_0 = 0$ and $b_N \ge 0$, and rescaling positively so $a_i \ge 1$ and $b_i \ge 1$ for all $1 \le i \le N - 1$ preserves every strict anti-diagonal comparison on every level $k \in \{1, \dots, 2N - 1\}$. [Reduction to positive interior ordinates](single-arch-rank-certificate.md#statement-and-sharpness)

Fix $t \in \{0, 1\}$ with center row $m_t(k) = \lfloor (k + t)/2 \rfloor$, and suppose toward a contradiction that $L_t(a, b) \le N - 2$. At level $k = N$, both center indices $\lfloor N/2 \rfloor, \lceil N/2 \rceil$ lie in $\{1, \dots, N - 1\}$, so $s_{N, N} = a_N + b_0 = 0 \lt a_{m_t(N)} + b_{N - m_t(N)}$ contributes at least one unit on level $N$. Any violating configuration therefore satisfies $\ell(k, m_t(k)) \le h_k$ for some nonnegative integer budget $(h_1, \dots, h_{2N-1})$ with $h_N \ge 1$ and $\sum_{k=1}^{2N-1} h_k = N - 2$; there are $\binom{3N - 5}{N - 3}$ such budgets per staircase ($1820$ per staircase at $N = 7$, $11628$ per staircase at $N = 8$).

Whenever $h_k = 0$, every cell $i \ne m_t(k)$ on level $k$ satisfies $s_{k, i} - s_{k, m_t(k)} \ge 0$. At any internal certificate node specifying a level $k$ and $h_k + 1$ distinct non-center cells $i_0, \dots, i_{h_k}$, the strict chain $s_{k, i_0} \lt \dots \lt s_{k, i_{h_k}} \lt s_{k, m_t(k)}$ would force at least $h_k + 1$ distinct smaller values on level $k$, exceeding $h_k$; hence at least one consecutive weak reverse inequality holds (including equality). At every leaf of the resulting finite branch tree, the certificate provides positive integer multipliers for a subset of the active linear inequalities $c_r \cdot x \ge d_r$ in $x = (a_1, \dots, a_{N-1}, b_1, \dots, b_N) \in \mathbb{R}^{2N-1}$ whose weighted coefficient vector vanishes identically while the weighted right-hand side is strictly positive, certifying infeasibility over $\mathbb{R}$.

| $N$ | Staircases | Total budgets $2\binom{3N-5}{N-3}$ | Integer contradictions | Comparison splits |
|---:|---:|---:|---:|---:|
| 7 | 2 | 3,640 | 4,174 | 498 |
| 8 | 2 | 23,256 | 25,622 | 2,179 |

Exhaustive exact-integer replay of all $3640 + 23256 = 26896$ budget trees closes every branch. $\square$

---

## 2. All-length valley-pinned decomposition for two-turn differences

Suppose now that $N \ge 3$ is arbitrary and the nonzero successive differences $\phi_{m+1} - \phi_m$ of $\phi = b - a$ change sign **twice**. Swapping $(a, b) \leftrightarrow (b, a)$ negates $\phi \mapsto -\phi$ and preserves $R(a, b)$; we may therefore assume $\phi$ has canonical $\mathsf{N}$-shape (`Up -> Down -> Up`), meaning there exist turning indices $0 \lt p \lt v \lt N$ such that
$$
\phi_0 \le \phi_1 \le \dots \le \phi_p, \qquad \phi_p \ge \phi_{p+1} \ge \dots \ge \phi_v, \qquad \phi_v \le \phi_{v+1} \le \dots \le \phi_N,
$$
with $\phi_0 \lt \phi_p$, $\phi_p \gt \phi_v$, and $\phi_v \lt \phi_N$. In particular, $J := \#\{m : 0 \le m \lt N,\; \phi_m \ne \phi_{m+1}\} \ge 3$. Simultaneously, $\psi := a - b = -\phi$ is `Down -> Up -> Down` with interior valley at $p$ and interior peak at $v$.

Define the **valley-pinned ear deletion** $\mathcal{E}_v(a)$ of $a$ by successively deleting the leftmost available ear vertex $q \ne v$ strictly above its two current neighbors' chord, deleting $v$ only when no ear other than $v$ remains.

1. **Phase 1L and Phase 1R (non-crossing ears).** Before $v$ is deleted, ear deletions inside $(0, v)$ and $(v, N)$ do not interact across $v$. Phase 1L deletes $v - r$ interior sites of $(0, v)$, recording $v - r$ chords $(i, j) \subseteq [0, v]$ (all on anti-diagonals $k = i + j \lt 2v$) and leaving the lower convex hull $0 = u_0 \lt u_1 \lt \dots \lt u_r = v$ of $a|_{[0, v]}$. Phase 1R deletes $N - v - s$ interior sites of $(v, N)$, recording $N - v - s$ chords $(i, j) \subseteq [v, N]$ (all on anti-diagonals $k = i + j \gt 2v$) and leaving the lower convex hull $v = w_0 \lt w_1 \lt \dots \lt w_s = N$ of $a|_{[v, N]}$.
2. **Phase 2 (nested cross-valley chords).** Because $a$ is a strict single arch and $u_0 \text{--} \dots \text{--} u_r$ and $w_0 \text{--} \dots \text{--} w_s$ are convex chains, $v = u_r = w_0$ is the unique ear of the reduced $(r + s + 1)$-vertex chain. Deleting $v$ records $I_1 = (u_{r-1}, w_1)$, and the remaining $r + s - 2$ steps peel outward through a linearly nested sequence of $r + s - 2$ proper cross-valley chords
   $$
   [u_{r-1}, w_1] = I_1 \subset I_2 \subset \dots \subset I_{r+s-2} \subset I_{r+s-1} = [0, N].
   $$

Define the **cross-valley obstruction set** of $\mathcal{E}_v(a)$, and symmetrically the **cross-peak obstruction set** of the peak-pinned ear deletion $\mathcal{E}_p(b)$ on $b$, by
$$
D_v(a, b) := \big\{(u, w) \in \mathcal{E}_v(a) \setminus \{(0, N)\} : u \lt v \lt w,\; \phi_u \gt \phi_v,\; \phi_w \gt \phi_v,\; u + w \gt 2p\big\},
$$
$$
D_p(b, a) := \big\{(\tilde{u}, \tilde{w}) \in \mathcal{E}_p(b) \setminus \{(0, N)\} : \tilde{u} \lt p \lt \tilde{w},\; \phi_{\tilde{u}} \lt \phi_p,\; \phi_{\tilde{w}} \lt \phi_p,\; \tilde{u} + \tilde{w} \lt 2v\big\}.
$$
Also partition the safe chords by the three monotone anti-diagonal zones $k \le 2p$, $2p \lt k \lt 2v$, and $k \ge 2v$:
$$
Z_L(a) := \#\{(i, j) \in \mathcal{E}_v(a) : i + j \le 2p\}, \qquad Z_R(b) := \#\{(i, j) \in \mathcal{E}_p(b) : i + j \ge 2v\},
$$
$$
Z_M(a) := \#\{(i, j) \in \mathcal{E}_v(a) \setminus D_v(a, b) : 2p \lt i + j \lt 2v\}, \qquad Z_M(b) := \#\{(i, j) \in \mathcal{E}_p(b) \setminus D_p(b, a) : 2p \lt i + j \lt 2v\}.
$$

**Theorem 2.** Let $a, b \in \mathbb{R}^{N+1}$ be any two real single-arch profiles whose difference $\phi = b - a$ has canonical two-turn $\mathsf{N}$-shape with turning peak $p$ and interior valley $v$ ($0 \lt p \lt v \lt N$), allowing arbitrary plateaus, unequal chord slopes, and sum ties. Put $J = \#\{m : 0 \le m \lt N,\; \phi_m \ne \phi_{m+1}\} \ge 3$. Then
$$
\Phi_{N,N}(a, b) \ge \max\Big(J - 2\,\min\big(|D_v(a, b)|, |D_p(b, a)|\big),\;\; 2\,Z_L(a) + 2\,\max\big(Z_M(a), Z_M(b)\big) + 2\,Z_R(b) + J - 2(N - 1)\Big).
$$
In particular, write $d=\min(|D_v(a,b)|,|D_p(b,a)|)$ and $Z=Z_L(a)+\max(Z_M(a),Z_M(b))+Z_R(b)$. The displayed bound gives $\Phi_{N,N}\ge0$ if $d\le\lfloor J/2\rfloor$ or $Z\ge N-1-\lfloor J/2\rfloor$. It gives $\Phi_{N,N}>0$ if $2d<J$ or $2Z+J>2(N-1)$. At equality in one test the other can still give a strict bound. In particular $d\le1$ suffices for strict positivity since $J\ge3$. If the two intervals on either side of $v$ are themselves strict arches then $D_v$ is empty. Another sufficient condition for $D_v=\emptyset$ is that **every** left-hull vertex before $v$ has $\phi_u\le\phi_v$. Testing only the last such vertex can miss obstructed chords on a plateau.

**Proof.** In any ear deletion of $a$, chords on a fixed anti-diagonal $k = i + j$ are strictly nested, and if $[i', j'] \subset [i, j]$ with $i + j = i' + j' = k$ and central indices $(m, m') = (\lfloor k/2 \rfloor, \lceil k/2 \rceil)$, the ear property gives $a_i + a_j \lt a_{i'} + a_{j'} \lt a_m + a_{m'}$. Assign one feasible sum $z(i, j) \in S_k$ to each chord $(i, j) \in \mathcal{E}_v(a) \setminus D_v(a, b)$ as follows:

- **Left zone ($k = i + j \le 2p$).** Choose $z(i, j) := a_j + b_i = a_i + a_j + \phi_i$. Since $i \lt m \le m' \le p$ and $\phi$ is nondecreasing on $[0, p]$, we have $\phi_i \le \phi_m \le \phi_{m'}$, so $z(i, j) \lt a_m + a_{m'} + \min(\phi_m, \phi_{m'}) = c_k^- \le c_k^+$. For nested $[i', j'] \subset [i, j]$ on level $k \le 2p$, $i \lt i' \lt m \le p$ gives $\phi_i \le \phi_{i'}$ and $a_i + a_j \lt a_{i'} + a_{j'}$, whence $z(i, j) \lt z(i', j')$. Note that no chord on $k \le 2p$ belongs to $D_v(a, b)$, so all $Z_L(a)$ chords on $k \le 2p$ supply strictly distinct values below $c_k^-$.
- **Remaining anti-diagonals ($k = i + j \gt 2p$).** Choose $z(i, j) := \min(a_i + b_j, a_j + b_i) = a_i + a_j + \min(\phi_i, \phi_j)$.
  1. For the outermost chord $(0, N)$ (when $k = N \gt 2p$), every interior index $0 \lt x \lt N$ satisfies $a_x \gt \frac{N-x}{N} a_0 + \frac{x}{N} a_N$ and $b_{N-x} \gt \frac{x}{N} b_0 + \frac{N-x}{N} b_N$. Adding gives $a_x + b_{N-x} \gt \frac{N-x}{N}(a_0 + b_N) + \frac{x}{N}(a_N + b_0) \ge \min(a_0 + b_N, a_N + b_0) = z(0, N)$. Since every other chord $(i', j') \ne (0, N)$ on level $N$ has $0 \lt i' \lt j' \lt N$ (and both central indices of level $N$ lie in $(0, N)$), $z(0, N)$ is strictly smaller than $c_N^-$ and strictly smaller than every other assigned value on level $N$.
  2. For any proper chord $(i, j) \in \mathcal{E}_v(a) \setminus D_v(a, b)$ with $(i, j) \ne (0, N)$ and $i + j = k \gt 2p$, either $j \le v$ (where $\phi$ is `Up -> Down` on $[0, v]$, so $\min_{[i, j]} \phi = \min(\phi_i, \phi_j)$), or $i \ge v$ (where $\phi$ is nondecreasing on $[v, N]$, so $\min_{[i, j]} \phi = \phi_i = \min(\phi_i, \phi_j)$), or $i \lt v \lt j$ with $\min(\phi_i, \phi_j) \le \phi_v$ (where $\min_{[i, j]} \phi = \min(\phi_i, \phi_j, \phi_v) = \min(\phi_i, \phi_j)$). In all three cases, $\min(\phi_i, \phi_j) = \min_{x \in [i, j]} \phi_x$. Because $m, m' \in [i, j]$, $z(i, j) \lt a_m + a_{m'} + \min(\phi_m, \phi_{m'}) = c_k^-$. Moreover, for any kept inner chord $[i', j'] \subset [i, j]$ on level $k$, $\min(\phi_i, \phi_j) = \min_{[i, j]} \phi \le \min_{[i', j']} \phi \le \min(\phi_{i'}, \phi_{j'})$ and $a_i + a_j \lt a_{i'} + a_{j'}$, so $z(i, j) \lt z(i', j')$.

Thus all $(N - 1) - |D_v(a, b)|$ chords of $\mathcal{E}_v(a) \setminus D_v(a, b)$ yield mutually distinct values strictly below $c_k^- \le c_k^+$, contributing $2((N - 1) - |D_v(a, b)|)$ units to $R(a, b)$. At each odd level $k = 2m + 1$ with $\phi_m \ne \phi_{m+1}$, $c_{2m+1}^- \lt c_{2m+1}^+$ contributes one further unit distinct from all values strictly below $c_{2m+1}^-$. Hence $R(a, b) \ge 2(N - 1) + J - 2|D_v(a, b)|$.

Applying the identical argument to $(b, a)$ with $\psi = -\phi$ (reversing the index role on $k \ge 2v$, where $v \le m \le m' \lt j \le N$ and $\psi$ is nonincreasing so $z^R(i, j) := a_j + b_i = b_i + b_j + \psi_j$ lies strictly below $c_k^-$ and nests strictly across all $Z_R(b)$ chords) gives $R(a, b) \ge 2(N - 1) + J - 2|D_p(b, a)|$. Finally, since the three anti-diagonal ranges $k \le 2p$, $2p \lt k \lt 2v$, and $k \ge 2v$ are pairwise disjoint, taking the $Z_L(a)$ chords of $\mathcal{E}_v(a)$ on $k \le 2p$, whichever of $\mathcal{E}_v(a) \setminus D_v(a, b)$ or $\mathcal{E}_p(b) \setminus D_p(b, a)$ is larger on $2p \lt k \lt 2v$, the $Z_R(b)$ chords of $\mathcal{E}_p(b)$ on $k \ge 2v$, and the $J$ odd central jumps yields $R(a, b) \ge 2 Z_L(a) + 2\max(Z_M(a), Z_M(b)) + 2 Z_R(b) + J$. Subtracting $2(N - 1)$ proves both bounds. $\square$

---

## 3. Exact counterexamples to proposed valley-crossing counting rules

For any candidate set of index pairs $\mathcal{C}$, write $\mathrm{cap}(\mathcal{C})$ for the value of the double-staircase sum when each $S_k$ is restricted to the two orientations $a_i + b_j, a_j + b_i$ of pairs $(i, j) \in \mathcal{C}$ with $i + j = k$ together with the two central sums at level $k$. Every rule of the form $\mathrm{cap}(\mathcal{C}) \ge 2(N - 1)$ is a sufficient condition for $\Phi_{N,N}(a, b) \ge 0$. In the two-turn setting, four natural chord-selection rules fail; on every example below, exact evaluation confirms $\Phi_{N,N}(a, b) \gt 0$, so each example refutes only the proposed counting rule and not the envelope inequality itself.

### 3.1 Single-profile ear triangulations fail uniformly at $N = 7$

Take $N = 7$ and
$$
a = (0, 1, 26, 184, 114, 71, 34, 0), \qquad b = (0, 3909, 3934, 2398, 2696, 3287, 3307, 3626),
$$
with two-turn difference $\phi = (0, 3908, 3908, 2214, 2582, 3216, 3273, 3626)$ ($p = 2, v = 3$, plateau $\phi_1 = \phi_2$). Both $a$ and $b$ are strict single arches ($7 b_i \gt 3626 i$ for $1 \le i \le 6$). Because $a$ is strictly convex on $[0, 3]$ and strictly convex on $[3, 7]$, every legal ear deletion of $a$ must remove $v = 3$ first and admits **only three** distinct chord sets:
$$
\mathcal{T}_1 = \{(2,4),(2,5),(1,5),(1,6),(1,7),(0,7)\}, \quad \mathcal{T}_2 = \{(2,4),(2,5),(2,6),(1,6),(1,7),(0,7)\},
$$
$$
\mathcal{T}_3 = \{(2,4),(2,5),(2,6),(2,7),(1,7),(0,7)\}.
$$
Every proper chord crosses the valley $v = 3$ into high-$\phi$ endpoints, and **all three** legal triangulations have $\mathrm{cap}(\mathcal{T}_r) = 8 \lt 12 = 2(N - 1)$ (a shortfall of $-4$). By contrast, the full anti-diagonals give $L_0 = 20$, $L_1 = 19$, and **$\Phi_{7,7}(a, b) = 27 \gt 0$** (surplus on levels $2, 3, 4, 5, 10, 11, 12$ from boundary and $b$-ear pairs covers the shortfall with room to spare).

Single-profile ear rules also fail at $N = 7$ when both endpoint chords are horizontal ($a_0 = a_7 = b_0 = b_7 = 0$) or when $\phi_0 = \phi_v$:
- For $a = (0, 29, 44, 45, 55, 58, 43, 0)$ and $b = (0, 852, 499, 259, 27, 10, 43, 0)$, $\phi = (0, 823, 455, 214, -28, -48, 0, 0)$ has two turns ($p = 1, v = 5$), highest-lift ear deletion gives $\mathrm{cap} = 10 \lt 12$, and **$\Phi_{7,7}(a, b) = 39 \gt 0$**.
- For $a = (0, 1, 8, 17, 46, 64, 26, 0)$ and $b = (0, 840, 258, 194, 46, 64, 106, 80)$, $\phi = (0, 839, 250, 177, 0, 0, 80, 80)$ satisfies $\phi_0 = \phi_5 = 0$, valley-pinned $\mathcal{E}_5(a)$ gives $\mathrm{cap}(\mathcal{E}_5(a)) = 11 \lt 12$ (because $(1, 7)$ and $(3, 5)$ collide at $81$ on level $8$ while $(2, 6)$ and $(3, 6)$ exceed $c_8^-, c_9^-$), and **$\Phi_{7,7}(a, b) = 35 \gt 0$**.

### 3.2 Sum-profile ear triangulations $h = a + b$ can fall below $2(N - 1)$ at $N = 7$

Take $N = 7$ and
$$
a = (0, 112, 45, 8, 231, 53, 736, 0), \qquad b = (0, 112, 45, 300, 90, 53, 736, 0),
$$
so $\phi = (0, 0, 0, 292, -141, 0, 0, 0)$ ($p = 3, v = 4$) and $h = a + b = (0, 224, 90, 308, 321, 106, 1472, 0)$. The sum profile $h$ admits four legal ear-deletion chord sets, with capacities $11, 13, 13, 15$: specifically, $\mathcal{T}_h = \{(0, 2), (0, 5), (0, 7), (2, 5), (3, 5), (5, 7)\}$ gives $\mathrm{cap}(\mathcal{T}_h) = 11 \lt 12$ because $(2, 5)$ ties $c_7^- = 98$ on level $7$, whereas $\max_{\mathcal{T}} \mathrm{cap}(\mathcal{T}) = 15 \ge 12$ and **$\Phi_{7,7}(a, b) = 19 \gt 0$**. Thus an arbitrary or turning-pinned ear triangulation of $a + b$ does not automatically reach $2(N - 1)$.

### 3.3 Valley-star augmentation $\mathcal{E}_v(a) \cup \mathrm{Star}(v)$ fails at $N = 10$

Because $\min_{[u, w]} \phi = \phi_v$ on cross-valley chords in $D_v(a, b)$, it is natural to augment $\mathcal{E}_v(a)$ by all pairs $(x, v)$ ($0 \le x \le N$) carrying $b_v = a_v + \phi_v$. At $N = 10$ ($2(N - 1) = 18$), take
$$
a = (0, 1, 17, 33, 167, 135, 763, 24, 14, 7, 0), \qquad b = (0, 1386, 584, 437, 344, 312, 803, 519, 509, 502, 543),
$$
with $\phi = (0, 1385, 567, 404, 177, 177, 40, 495, 495, 495, 543)$ ($p = 1, v = 6$). Because $a_6 = 763$ and $b_6 = 803$ are simultaneously large at $v = 6$, $\mathrm{Star}(6)$ fails to undercut the adjacent central sums while $\mathcal{E}_6(a)$ still loses across $v = 6$, giving $\mathrm{cap}(\mathcal{E}_6(a) \cup \mathrm{Star}(6)) = 17 \lt 18$, whereas $\mathrm{cap}(\mathcal{E}_1(b)) = 37 \ge 18$ and **$\Phi_{10,10}(a, b) = 76 \gt 0$**.

### 3.4 Choosing the better profile $\max(\mathrm{cap}(\mathcal{E}_v(a)), \mathrm{cap}(\mathcal{E}_p(b)))$ fails at $N = 29$

Finally, even taking the larger of the two valley/peak-pinned single-profile capacities can fail when $a$ has a sharp spike at $v$ with a convex right tail while $b$ has a reverse-symmetric spike at $p$ with a convex left tail. For $M = 14$, $N = 2M + 1 = 29$, $p = 14$, $v = 15$, and $\lambda = 200$, define $a_0 = a_{29} = 0$, $a_{14} = 1$, $a_{15} = 500000$, $a_j = (29 - j)(30 - j)/2$ for $16 \le j \le 28$, and determine $a_1, \dots, a_{13}$ recursively from $\phi_0 = -29\lambda$ by setting $a_i = a_{29-i} + \lambda(2i - 29) - \phi_{i-1}$ for $1 \le i \le 7$ and $a_i = 1$ for $8 \le i \le 13$, with $b_i = a_{29-i} + \lambda(2i - 29)$. Both $a$ and $b$ are strict single arches and $\phi = b - a$ has exact two-turn $\mathsf{N}$-shape, yet
$$
\mathrm{cap}(\mathcal{E}_{15}(a)) = 54 \lt 56 = 2(N - 1) \qquad \text{and} \qquad \mathrm{cap}(\mathcal{E}_{14}(b)) = 51 \lt 56 = 2(N - 1).
$$
Nevertheless, on this exact pair Theorem 2's three-zone hybrid bound gives $2(14) + 2(1) + 2(13) + 15 - 56 = +15 \gt 0$ (so Theorem 2 already proves $\Phi_{29,29}(a, b) \ge 15 \gt 0$), the pooled union gives $\mathrm{cap}(\mathcal{E}_{15}(a) \cup \mathcal{E}_{14}(b)) = 87 \ge 56$, and **$\Phi_{29,29}(a, b) = 735 \gt 0$**.

---

## 4. Verification scope

- **Written proof and exact certificates:** Theorem 1 settles all equal-length single-arch pairs unconditionally at $N = 7$ and $N = 8$ (extending $N \le 6$ to $N \le 8$) via exact integer Farkas certificates replayed in [check_two_turn_single_arch.py](../../checks/planar-triangulation/check_two_turn_single_arch.py) from [seven_eight_arch_rank.json.gz](../../checks/planar-triangulation/seven_eight_arch_rank.json.gz). Theorem 2 proves the all-length two-turn lower bounds across arbitrary real ordinates, plateaus, chord slopes, and sum ties.
- **Core Lean 4 formalization:** [TwoTurnSingleArch.lean](../../proofs/planar-triangulation/TwoTurnSingleArch.lean) (compiled with `lean -DwarningAsError=true` in core Lean 4, zero external imports, standard axioms only) uses integer-valued profiles or scalar inequalities for its general lemmas. It proves the inductive subinterval endpoint-minimum theorems on $[0, v]$ and $[v, N]$, the three-point cross-valley minimum theorem and safe cross-valley nesting inequality (`twoTurn_safe_cross_valley_min`), left-zone domination and anti-diagonal nesting (`left_zone_chord_dom_and_nest`), general safe-chord domination (`safe_endpoint_chord_dom_and_nest`), the scaled single-arch outermost-chord inequality (`outermost_chord_strict_below_interior`), strict odd-jump central gaps (`odd_jump_strict_central_gap`), the obstruction and three-zone margin bounds, and kernel-checked (`decide`) verifications of the $N = 7$ uniform all-triangulation failure ($\mathrm{cap} - 12 = -4$, $\Phi_{7,7} = 27$) and sum-profile triangulation failure ($\mathrm{cap} - 12 = -1$, $\Phi_{7,7} = 19$).
The all-length lower bounds of Theorem 2 apply with the stated obstruction and zone counts. The full two-turn inequality at every length remains a separate question. The underlying triangulation inequality is proved by the [convex-layer argument](../../papers/planar-triangulation-inequality.md).

**Independent replay, December 5, 2026.** The archived Python verifier closed all 26,896 budget trees and reproduced the six archived examples. Lean 4.33.1 compiled the pinned file with warnings treated as errors, including both finite $\texttt{decide}$ examples. The arbitrary-real certificate proof uses exact integer linear inequalities replayed in Python; Lean does not replay that archive. In Section 3.1 the horizontal-endpoint example concerns the specified highest-lift choice, while the first example tests every legal ear triangulation. Section 3.2 gives an example where a chosen triangulation fails and another succeeds.

From the repository root, run:

```sh
python3 -I checks/planar-triangulation/check_two_turn_single_arch.py
lean -DwarningAsError=true proofs/planar-triangulation/TwoTurnSingleArch.lean
```
