# The matching weight-four single-check sector

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let V be the 27 ternary words of length four with zero coordinate sum. In the matching sector write C as a 27 by 27 matrix. Let g_a=C_aa and M_d be the sum of |C_ab|² over all ordered pairs with Hamming distance d. The diagonal-origin block of the form, scaled by 16, has entries S_ab=(-1)^d with S_aa=1. Distance-three and distance-four entries make the contributions 8M_3 and 16M_4. The remaining distance-two entries form triples T: fix the two mismatched coordinate positions and their ordered symbols, and vary the two matching symbols subject to the parity constraint. Each triple contributes 4|Σ_{C_ab in T} C_ab|². All assertions follow by multiplying the four matrices 2I−|vec(I)><vec(I)| at the physical sites.

For arbitrary rank at most two,

  g* S g ≥ 2‖g‖²−‖g‖₁² ≥ −2(M₂+M₃+M₄).

The first inequality is the triangle inequality applied term by term. For the second, choose a diagonal unitary matching the phases of g; this gives ‖g‖₁ ≤‖C‖_* ≤√2 ‖C‖_F. Consequently a violating matrix must satisfy

  M₂ > 3M₃ + 7M₄ + 2 Σ_T |Σ_{C_ab in T} C_ab|².

In particular it must have destructive interference on at least one distance-two triple. In particular the expectation is nonnegative whenever each distance-two triple contains at most one nonzero coefficient, since the triple-square sum is then exactly $M_2$.

## Second variation at every two-word diagonal zero

For a≠b, let C₀=E_aa−S_ab E_bb, and write I={a,b}. Its central-block gradient at k∉I is d_k=S_ka−S_ab S_kb∈{−2,0,2}; the gradient at both occupied coordinates is zero. The rank-two manifold near C₀ is the Schur graph C_{J,J}=C_{J,I}(C_{I,I})⁻¹C_{I,J}, J=V\I. Thus a tangent matrix B is supported on rows or columns in I. To quadratic order, in addition to its ordinary form, the Hessian in direction B contains

  2 Re Σ_{k∉I} d_k (B_ka B_ak−S_ab B_kb B_bk).

A distance-two triple consists of three disjoint ordered edges (u+t e, v+t e) indexed by t∈F₃, where v−u is a direction r of weight two and e a weight-two direction on the other two positions. Its six endpoints belong to the nine-word grid u+span(r,e). All differences within this grid have even weight, hence S=+1 throughout it. If the triple contains two distinct tangent entries, their edges are disjoint, so both a and b lie in this grid. For every endpoint k in it, d_k=0. These triples therefore carry no curvature coupling and can be kept as nonnegative squares. If a tangent entry touching k has d_k≠0, its distance-two square contains no other tangent entry, and so contributes 4|B|². Distances three and four contribute at least 8|B|². Thus every pair B_ka,B_ak or B_kb,B_bk used in a nonzero curvature term has cost at least 4(|u|²+|v|²), whereas the magnitude of its mixed term is ≤2(|u|²+|v|²). Moreover, the diagonal tangent entries contribute a positive semidefinite two-site S principal block. The full second variation is consequently nonnegative. A quartic or global violation is not excluded.

## Two examples that constrain a proof

Let $D=\{x\in\mathbb F_3^4:\sum_i x_i=0\}$ and put $x=0000,y=1110,z=1200$. Their pairwise Hamming distances in order $xy,xz,yz$ are $3,2,2$. On these three row and column indices take

$$C=\begin{pmatrix}1&0&-1\\0&1&0\\1&0&-1\end{pmatrix},$$

zero elsewhere. It has rank two. In units of sixteen times the normal Werner expectation, its equal-string sector is the signed Hamming matrix $S_{ij}=(-1)^{d(i,j)}$ applied to $d=(1,1,-1)$, giving $-3$. All offdiagonal entries at Hamming distance three or four vanish. At distance two the two nonzero entries belong to different oriented displacements, so each contributes $4$ times its modulus squared. The full expectation is $5/16$ for this unnormalized $C$. Thus any lower bound dropping all positive two-displacement coherent fibre sums fails, even on three occupied rows, and positivity necessarily couples these terms to the matched sector.

For comparison the exact zero $C_0=(|0000\rangle\langle0000|+|1110\rangle\langle1110|)/\sqrt2$ has strictly positive probability on every one of the sixteen physical Bell-hit subsets (a hit means projection onto the normalized one-site maximally entangled vector). If $l$ of the three differing positions are unhit, the cross-to-diagonal ratio for a fixed subset is $(-1/2)^l$; at each other position the ratio equals one. Thus each exact-subset probability is the positive diagonal probability times $1+(-1/2)^l>0$. The distribution generating function by total count of hits is

$$\frac{(t+2)^4+(t-1)^3(t+2)}{81}=\frac{14+37t+21t^2+7t^3+2t^4}{81}.$$

It vanishes at $t=-1/2$ as required. Any scalar spectral minorant of the endpoint which weakens its coefficient on at least one of the sixteen hit patterns therefore has negative expectation on this equal-syndrome rank-two test. This precludes a proof by a strictly weaker pointwise sector function alone, including lower-degree polynomials in the same event count.
