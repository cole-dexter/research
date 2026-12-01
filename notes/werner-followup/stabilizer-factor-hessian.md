# Full rank-two Hessians at shared-stabilizer factor zeros

Cole Dexter and GPT 6.2 Astra · Technical note · December 1, 2026

Consider the four-qutrit Werner form $q(C)=\langle C,H C\rangle_F$, where $H$ is the product of four copies of $A\mapsto A-\tfrac12\operatorname{Tr}(A)I_3$, acting on the four physical sites. In collective and residual coordinates take $C=L\otimes xy^*$, with the Weyl coefficients of $L$ supported on an affine line and $x,y$ any two basis vectors of the **same** three-qutrit stabilizer basis. At every nonzero rank-at-most-two matrix of this form with $q(C)=0$, the first variation vanishes on the full rank-two matrix manifold, and its Hessian there is positive semidefinite. Thus a perturbation through these zeros, including one that breaks the factorization, cannot decrease $q$ to first or second order. A higher-order decrease along a Hessian null direction remains possible. [Collective and physical coordinates](weyl-dual.md) · [Positivity for collective factors and residual dyads](collective-product.md)

The table counts profiles after choosing a horizontal affine line, fixing its offset to zero or one, and fixing the eigenlabel of $y$. Each profile records the residual stabilizer subspace, the eigenlabel difference of $x$ and $y$, and the ordered logical weights. Scalar multiples, translations of the missing pivot, and translations of the stabilizer labels have the same inertia. No identification between different residual stabilizer subspaces enters the count.

| Line | Logical squared coefficient weights, up to order | Profiles | Positive real dimensions | Real nullity |
|---|---|---:|---:|---:|
| Through zero | $4:1:1$ | 144 | 530 | 110 |
| Through zero | $0:1:1$ | 1 | 566 | 74 |
| Away from zero | $4:1:1$ | 144 | 530 | 110 |

## Finding all zeros in this family

Let $\omega=e^{2\pi i/3}$ and $W_{u,v}=X^u Z^v$, with $X|t\rangle=|t+1\rangle$ and $Z|t\rangle=\omega^t|t\rangle$. Write $[g,w]=g_u\cdot w_v-g_v\cdot w_u$ over $\mathbb F_3$. A residual stabilizer basis is the joint eigenbasis of three independent commuting Weyls, specified by a Lagrangian subspace with row-reduced basis $g_1,g_2,g_3$ in $\mathbb F_3^6$. Full row-reduced enumeration gives 1,120 subspaces. For each there are 27 eigenlabel differences. The Bell probabilities of $xy^*$ are uniform over the 27 residual Weyls taking $y$ to the eigenline of $x$. Indeed $|\langle x,W_w y\rangle|$ is one for each such Weyl and zero for every other label. Translating both eigenlabels by a common residual Weyl preserves $H$, because this is a product of physical-site Weyls. We may fix $y$ to have eigenvalue one on each generator.

A common physical Clifford transformation takes the logical line to $(k,l)$, $k=0,1,2$, with $l=0$ or $1$. It preserves $H$ and maps residual stabilizer bases to residual stabilizer bases. Write $h_{k,l}(w)=(-1/2)^{m}$, where $m$ is the number of physical identity sites in the Weyl labeled by $((k,l),w)$. For a given coset put $b_k=16\sum_w h_{k,l}(w)$ over its 27 Weyls. The physical expectation on a unit matrix is $b\cdot p/(16\cdot27)$ for the logical squared coefficient probabilities $p_k$. The full logical probability region on a line is the disk $\sum p_k=1,\ \sum p_k^2\le1/2$. Its center is $(1/3,1/3,1/3)$ and its radius in this plane is $1/\sqrt6$. [Disk and Clifford covariance](collective-product.md#from-nine-collective-charges-to-two-disks)

Write $s=\sum_k b_k$. The check finds $s>0$ and $s^2\ge\sum_k b_k^2$ for every case. The latter is precisely nonnegativity of the disk minimum. Equality holds exactly when the disk touches the zero hyperplane, at the unique point $p_k=(s-b_k)/(2s)$. This test of every coset and both offsets gives the three rows of the table without choosing the masses in advance.

Since $L$ is singular, its three complex Weyl coefficients sum to zero after weighting by the respective phases at a missing pivot. At either mass pattern in the table, the longest of the three lengths equals the sum of the other two. Thus the coefficients at that pivot are determined up to a common scalar: $-2,1,1$ with the $-2$ on the heavy term, or $0,-1,1$ when two terms survive. A logical Weyl translation moves the missing pivot to the chosen representative. This transformation is a physical product of Weyls. The other two pivot values are nonzero and have equal moduli.

## The rank-two chart and its 41 pieces

Use a logical Fourier basis in which $Z_{\rm new}=X_{\rm old}$ and $X_{\rm new}=Z_{\rm old}^{-1}$. For the residual basis choose commuting shifts $f_i$ with $[g_i,f_j]=-\delta_{ij}$. A Weyl with old labels $(k,l,w)$ has new displacement and clock
$$
 a=(-l,-[g_1,w],-[g_2,w],-[g_3,w]),\qquad
 b=(k,[f_1,w],[f_2,w],[f_3,w]).
$$
Changing the Weyl by a scalar phase leaves its eigenprojector for this calculation unchanged. For fixed displacement $a$, a matrix coordinate has row $u+a$ and column $u$. Let $K_a$ be the compression of $1296H$ to that sector. Fourier inversion gives
$$
 (K_a)_{u,v}=\sum_{b\in\mathbb F_3^4}16h(a,b)\,\omega^{b\cdot(u-v)}.
$$
Indeed the normalized Weyl entries are $\omega^{b\cdot u}/9$ on these 81 coordinates, giving the Fourier denominator 81 and the scale $1296=81\cdot16$. Here $h(a,b)$ is the physical eigenvalue at the corresponding old label.

The base matrix has entries $c_j$ at $(j+d,j)$ for two pivot columns $j\in P$ and is zero elsewhere. Its displacement $d$ has the logical shift $-l$ and the residual shift taking $y$ to $x$. A tangent $E$ is supported on columns $P$ and rows $P+d$, taking the union of these sets of entries. Completing the two-by-two pivot by the Schur complement gives $C+tE+t^2A+O(t^3)$. For a nonpivot row $i+d$ and nonpivot column $k$,
$$
 A_{i+d,k}=\sum_{j\in P}E_{i+d,j}E_{j+d,k}/c_j .
$$
Set $Z_i=(1296H C)_{i+d,i}=\sum_{j\in P}(K_d)_{i,j}c_j$. All other displacements of $HC$ vanish. The check verifies $Z_i=0$ for $i\in P$, giving stationarity even for tangents that break the factorization. The coefficient of $t^2$ in $1296q$ is then
$$
 \langle E,1296H E\rangle_F+
 2\operatorname{Re}\sum_{i\notin P,\,j\in P}
 \frac{\overline{Z_i}}{c_j}E_{i+d,j}E_{j+d,i}.
$$
The ordinary real Hessian is twice this coefficient. The factor of two preserves inertia.

For $v\ne0$ the curvature term couples sectors $d+v$ and $d-v$, with $v=i-j$. Take variables in the first sector as written and conjugate those in the second. The displayed real quadratic form becomes Hermitian in these variables, with diagonal blocks $K_{d+v}$ and $\overline{K_{d-v}}$ restricted to allowed entries. The off-diagonal coefficient for the two coupled entries is $Z_i/\overline{c_j}$. The sector $v=0$ has only two tangent entries and no curvature term. Each nonzero sector has at most four tangent entries because column $u$ is allowed if $u\in P$ or $u+v\in P$. Thus the index set consists of one block of size two and 40 blocks of size at most eight.

Multiplying all blocks by the common $|c_j|^2>0$ gives coefficients in $\mathbb Z[\omega]$. The checker eliminates positive diagonal pivots by fraction-free Hermitian Schur complements. A zero diagonal is accepted only if its entire remaining row vanishes. This proves positive semidefiniteness and counts the rank of each block. The total dimension before realification is $2(81+81-2)=320$, the dimension of the smooth rank-two matrix manifold. Conjugating a group of variables is a real-linear coordinate change. Each positive complex eigenvalue therefore contributes two positive real directions, and each complex kernel dimension two real null directions. All dimensions in the table refer to the affine rank-two stratum before fixing the norm or quotienting scalar phases.

## Reproduction

From the repository root, with Python 3 and NumPy, run

```sh
python3 checks/four-copy-werner/stabilizer-hessian/certify.py
python3 checks/four-copy-werner/stabilizer-hessian/check_coordinates.py
```

The [exhaustive checker](../../checks/four-copy-werner/stabilizer-hessian/certify.py) uses bounded integer tables for Weyl labels and Fourier counts. Elimination uses arbitrary-precision Python integers. As a separate convention check, the [physical-coordinate replay](../../checks/four-copy-werner/stabilizer-hessian/check_coordinates.py) constructs a full stabilizer change of basis and applies the original four partial-trace maps for one representative of each table row. It compares every entry of the gradient and the complete quadratic coefficient on a dense complex tangent with nonzero curvature. Both programs use exact arithmetic. The matrix test alone does not give a neighborhood of nonnegativity at any zero with Hessian nullity.

All 288 heavy representatives factor through a rank-two projector on a single physical site and a joint spectator dyad. The remaining light representative is locally supported on qubits. The known neighborhood theorem therefore controls all orders at these contacts. [Physical factorization and the full heavy contact families](heavy-product-zeros.md)
