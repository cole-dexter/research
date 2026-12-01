# Distance-two minors across coherent ternary parity fibres

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Let $H=\{x\in\mathbf F_3^4:\sum_i x_i=0\}$. For a matrix $C$ supported on $H\times H$ write $g_x=C_{xx}$, $S_{xy}=(-1)^{d(x,y)}$, and $M_j=\sum_{d(x,y)=j}|C_{xy}|^2$. A coherent fibre $T$ consists of three entries $(x_t,y_t)$ of distance two. Their row and column labels on the two mismatching coordinates are fixed. On the remaining pair of coordinates the matching labels shift by $(t,-t)$, $t\in\mathbf F_3$. Put
$$
 F=\sum_T\left|\sum_t C_{x_ty_t}\right|^2,\qquad
 B(C)=\sum_T\sum_{s<t}\left|\det C[\{x_s,x_t\},\{y_s,y_t\}]\right|.
$$
Use the normalization $Q=16q_4=g^*Sg+4F+8M_3+16M_4$.

The [matched-sector decomposition](weight-four.md) and the [trace-norm estimate](matching-bound.md) are previous inputs. The following transfer across the coherent fibres retains the absolute two-by-two minors of the coefficient matrix.

**Fibre transfer.** For matrices of any rank,
$$
 F\ge M_2-2B(C)-4M_4.
$$
Indeed
$$
 |C_{x_sy_s}C_{x_ty_t}|
 \le |\det C[\{x_s,x_t\},\{y_s,y_t\}]|+
 (|C_{x_sy_t}|^2+|C_{x_ty_s}|^2)/2.
$$
Expanding each fibre square proves the inequality once the crossed cells are counted. Each has distance four. Given such an ordered cell, its displacement consists of two $+1$s and two $-1$s. The mismatching pair of the fibre must consist of one of each, giving precisely four choices. For each such pair there is a unique shift on the complementary coordinates that recovers the two original fibre entries. Thus each distance-four cell occurs four times.

Suppose $\operatorname{rank}C\le2$, and denote the singular values by $s_1,s_2$ with zeros appended. Diagonal phase alignment yields $\sum_x |g_x|\le s_1+s_2$, and entrywise absolute values give $g^*Sg\ge2\|g\|_2^2-(\sum_x|g_x|)^2$. Retaining two of the four fibre weights and using the transfer for the other two therefore gives
$$
 Q(C)\ge (s_1-s_2)^2+2F+6M_3+6M_4-4B(C).
$$
If $u,v$ are unit Plücker vectors of the range and co-range planes, then $B(C)=s_1s_2\sum_{T,s<t}|u_{x_sx_t}v_{y_sy_t}|$. No phase conventions enter.

Consequently arbitrary rank-two matrices without any such opposite-edge minor are nonnegative. The only nonzero equality matrices with $B(C)=0$ are scalar multiples of $E_{xx}-S_{xy}E_{yy}$, $x\ne y$. In fact $Q=0$ forces $F=M_3=M_4=0$ and equal singular values. The fibre transfer forces $M_2=0$, so the matrix is diagonal on two words and its diagonal form is $|g_x+S_{xy}g_y|^2$. Conversely those diagonal matrices obey the stated equality and support conditions.

All 351 coordinate-pair zeros have [certified locally nonnegative neighborhoods](parity-zero-neighborhoods.md) in the rank-two variety. Therefore on the Frobenius unit sphere there is $\beta>0$ such that every matched rank-two violation satisfies $B(C)\ge\beta$. Otherwise a negative sequence with $B\to0$ would have a unit convergent subsequence. Its limit has rank at most two, $Q\le0$ and $B=0$, hence lies in a nonnegative neighborhood of a coordinate-pair zero. This gives an open exclusion even at vanishing violation magnitude. An explicit bound is $B(C)>10^{-6}$, as shown below.

For an entirely one-sided application let $E$ be a two-plane in the parity code having zero Plücker coordinate on all distance-two pairs. Any $C$ with range in $E$ on the matched block has $B(C)=0$. The two other syndromes are already nonnegative for arbitrary rank-two inputs, and the syndrome decomposition is exact, so the four-copy compression to $E$ and unrestricted Bob is positive semidefinite. For example take one basis vector supported on $\{0000,1200\}$ and the other on $\{0111,0222,1011,1122,2022,2112,2121,2211\}$, with all amplitudes nonzero. No distance-two pair crosses the two supports. Some distance-three pairs do cross. All four coordinates use three levels and the plane contains no product vector, since a product vector supported on a distance-two code must have single-word support.

For comparison, the [previous distance-three principal-minor bound](matched-near-support.md#a-condition-on-a-single-row-plane) involves a different contraction,
$$
 A(C)=s_1s_2\sum_{x<y:\,d(x,y)=3}|u_{xy}v_{xy}|,\qquad
 Q(C)\ge |\operatorname{Tr} C|^2+6M_3+16M_4+4F-4A(C).
$$
For fixed direction of the row difference, each unordered distance-two row pair occurs in exactly two of the opposite-edge terms in $B$. They are translated by $\pm(1,-1)$ on the other two coordinates. The column multiplicity is also two. Cauchy-Schwarz on these terms and on the disjoint distance-three principal pairs gives
$$
 A(C)+\tfrac12B(C)\le s_1s_2.
$$
In particular a violation must satisfy $|\operatorname{Tr}C|^2+\tfrac12(s_1-s_2)^2+5F+9M_3+19M_4<4s_1s_2$. These conditions do not decide the sign when both Plücker contractions are appreciable.

## An explicit normalized cutoff

Work at $\|C\|_F=1$. Suppose $Q(C)<0$ and $B=B(C)\le10^{-6}$. The bound gives $F+3(M_3+M_4)<2B$ and $(s_1-s_2)^2<4B$. Combining the first inequality with $M_2\le F+2B+4M_4$, we obtain
$$
 m:=M_2+M_3+M_4\le4B-2M_3+2M_4\le16B/3.
$$
In particular $s_2=(\sqrt{2-(s_1-s_2)^2}-(s_1-s_2))/2>0.70$. The singular values of $C$ differ from those of $\operatorname{diag}g$ by at most $\sqrt m$, the Frobenius norm of the off-diagonal part. Both of the two largest diagonal magnitudes, at $x,y$, thus exceed $0.69$, and the corresponding two-by-two principal block $D$ has $\|D^{-1}\|_{\rm op}<2$ by the same perturbation bound.

Write the remaining principal submatrix as $L D^{-1} R$ by rank two, using the two off-pivot strips $L,R$. The total magnitude $b$ of the diagonal off the pivot is at most $2\|L\|_F\|R\|_F\le m$. Since $g^*Sg<0$ and $S$ has entries of modulus one,
$$
 |g_x+S_{xy}g_y|^2\le2(|g_x|+|g_y|)b+b^2\le3m.
$$
Put $C_0=E_{xx}-S_{xy}E_{yy}$ and $\rho=(g_x-S_{xy}g_y)/2$. Then $\|C-\rho C_0\|_F^2\le m+b^2+3m/2\le3m\le16B$. The reverse triangle inequality gives $\sqrt2|\rho|\ge1-4\sqrt B$, so $|\rho|>0.7$ and $\|C/\rho-C_0\|_F<0.01$.

We verify that this last ball contains no negative rank-two matrices. Order the two pivot positions first and let $D_0=\operatorname{diag}(1,-S_{xy})$. The nearby rank-two manifold has pivot coordinates $X=(Z,L,R)$, with squared norm the sum of the squared Frobenius norms of its blocks. Its parametrization is
$$
 \Phi(X)=C_0+X+\eta(X),\qquad \eta(X)=L(D_0+Z)^{-1}R,
$$
where $X$ fills the pivot and two strips, and $\eta$ fills the trailing block. In particular $\|X\|\le\|\Phi(X)-C_0\|_F$. Set $K$ equal to the operator for $Q$, so $\|K\|_{\rm op}\le16$ by compression of the physical tensor. Use the real half-Hessian, i.e. the coefficient of a squared real curve parameter. At $X=0$ it is at least two on the orthogonal complement of its kernel $N$. This follows from the exact singleton and two-by-two blocks in the coordinate-zero calculation. The checker below verifies the lower bound on each nonzero eigenvalue. The prior polynomial stationarity identities show that $\Phi(X)$ has zero energy and gradient for $X\in N$ near zero. They apply on the whole ball of radius $0.01$ in $N$: the pivot part of a kernel element is a scalar multiple of $D_0$, so its completed matrix is a nonzero scalar times the polynomial stationary patch with the strips rescaled by that same scalar. [Stationary patch and real Hessian blocks](parity-zero-neighborhoods.md#integrating-the-null-directions)

Here are derivative bounds throughout $\|X\|\le r=0.01$. Let $h=(z,l,s)$ have unit norm and put $V=(D_0+Z)^{-1}$. Then $\|V\|_{\rm op}\le(1-r)^{-1}$. Differentiating the trailing block gives
$$
 D\eta[h]=l V R+L V s-L V z V R,\qquad
 D^2\eta[h,h]=2(l V s-l V z V R-L V z V s+L V z V z V R).
$$
Use $\|l\|\|R\|+\|L\|\|s\|\le r\sqrt{\|l\|^2+\|s\|^2}$ and twice the product of any two nonnegative norms is at most their sum of squares. These estimates give
$$
 \|D\eta[h]\|\le r/(1-r)+r^2/(2(1-r)^2)<2r,
$$
$$
 \|(D^2\eta_X-D^2\eta_0)[h,h]\|
 \le r/(1-r)+r/(1-r)^2+r^2/(1-r)^3<3r.
$$
Also $\|D^2\eta_0[h,h]\|\le1$ and $\|\Phi(X)-C_0\|\le r+r^2/(2(1-r))\le1.01r$. Applying these bounds to the real half-Hessian
$$
 \langle D\Phi[h],K D\Phi[h]\rangle+
 \operatorname{Re}\langle K\Phi,D^2\eta[h,h]\rangle
$$
shows that its difference from the central half-Hessian has absolute value at most
$$
 16r\bigl(4+4r+1.01(1+3r)+3\sqrt2\bigr)<150r<2.
$$
For any $X$ in the ball, the segment from its orthogonal projection onto $N$ to $X$ stays in the ball. At its start the value and first derivative vanish. Its direction lies in $N^\perp$, on which the second derivative is positive throughout. This proves nonnegativity at $X$, contradicting $Q(C)<0$.

In particular, a parity-code two-plane $E$ with unit Plücker vector $u$ satisfying $\sum_{d(x,y)=2,\ x<y}|u_{xy}|^2\le10^{-12}$ has nonnegative four-copy compression against unrestricted Bob. Indeed every normalized matched rank-two matrix with range $E$ has $2s_1s_2\le1$, so the opposite-pair counting and Cauchy–Schwarz give $B(C)\le10^{-6}$; rank one gives $B(C)=0$. The two nonmatching column syndromes are nonnegative independently. This statement allows small changes of $E$ within the parity code. The unrestricted matched rank-two problem remains open.

Run `python3 -BO checks/four-copy-werner/opposite_minors.py` for the fibre and edge multiplicities, the cross distances of the ten-word example, and the central curvature lower bound on all three pair orbits. The previous stationarity replay is `python3 -BO checks/four-copy-werner/parity_zero_neighborhood.py`. [Exact checks](../../checks/four-copy-werner/opposite_minors.py)
