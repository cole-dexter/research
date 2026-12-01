# Hessian nullity at a one-site projector with arbitrary spectators

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Let $P$ be a rank-two orthogonal projector on one qutrit and let $x,y$ be unit vectors on the three spectator qutrits. The four-copy endpoint has a critical zero at $C=P\otimes xy^*$. Define the 53-dimensional complex matrix space
$$
T_{x,y}=\{a y^*+x b^*:a,b\in\mathbb C^{27}\},
\qquad k=\dim_{\mathbb C}\ker(H_3|_{T_{x,y}}),
$$
where the restriction denotes the Hermitian compression. For vectorized matrices our convention is $H_j=(I-|\Omega_3\rangle\langle\Omega_3|/2)^{\otimes j}$ with $\Omega_3=\sum_i|ii\rangle$ and $q_j(D)=\langle D,H_jD\rangle$. We use the established three-copy endpoint inequality on all matrices of rank at most two. It makes the compression positive semidefinite, since every member of $T_{x,y}$ has rank at most two. [Three-copy endpoint, Tomar, Theorem 1.1](https://doi.org/10.5281/zenodo.23992387)

Mishra and Senthilkumar's Proposition 17 already proves criticality of these projector zeros, identifies the residual, and exhibits the three-copy form on $T_{x,y}$ inside the second variation. They show that nonnegativity at all such zeros is equivalent to the preceding-copy endpoint. They also prove that a positive range margin at $x$ gives precisely the tangent kernel of the projector-times-dyad family, with an explicit transverse gap, uniformly over the other spectator $y$. We use their reduction and keep track of the dimension of its kernel for each fixed pair. [Mishra–Senthilkumar, §6, Proposition 17](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L628-L639)

**Dimension corollary of the projector-core calculation.** On the unnormalized manifold of complex rank-two matrices, the real Hessian at $C$ is positive semidefinite and has nullity $110+6k$. The regular factor parametrization $C=UV^*$ adds eight gauge dimensions. For a real-algebraically generic pair $(x,y)$ one has $k=0$. At every pair with $k=0$, the endpoint has quadratic growth transverse to the 110-dimensional manifold of one-site projector zeros with arbitrary spectator dyad. For entangled three-party spectators $k$ can be positive; a Dicke example below has $k=7$.

The count $110+6k$ follows directly by counting the three independent traceless inner blocks in that calculation. Below we express degeneracy for a *fixed pair* as an incidence condition on the three-copy zeros, give an elementary generic-rank test, and compute $k=7$ exactly for the Dicke pair. The neighborhood conclusions for supported planes with fixed spectators have separate earlier proofs. [Prior neighborhood result](qubit-plane-neighborhoods.md)

There is also an earlier, distinct signed-GHZ calculation. Mishra and Senthilkumar’s Theorem 16 and the 8 November addendum establish the tangent-kernel and Morse–Bott conclusion at the signed GHZ zero. The addendum credits an independent audit for the all-copy Hessian calculation and records the authors’ numerical checks. At four copies that zero has physical nullity 74, or 82 before removing the factor gauge. Their genericity argument also uses polynomial rank conditions. The projector-times-dyad family considered here has its own 110-dimensional tangent space. [Mishra–Senthilkumar, Theorem 16](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L608-L620) · [Signed-GHZ addendum](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L1675-L1690)

The November 26 R004 note in the doubleMcyber open-results repository also calculates the complete normal Hessian at the aligned product spectator for every copy count. Its four-qutrit specialization gives nullity 110 and least positive Hessian eigenvalue $1/4$ in the real Frobenius metric. [Earlier calculation](https://github.com/doubleMcyber/open-results/blob/17dea9b2506eb7b7e8a716549837a172c9332521/results/R004-werner-hessian-equality/RESULT.md) Xinchen Yang also gives the four-qutrit aligned-product case in a November 28 public record. On the real 640-dimensional rank-two stratum his calculation identifies the 110-dimensional tangent kernel and certifies 530 positive rational pivots on a specified complement. Those pivots describe a congruence factorization. R004 gives the separate eigenvalue bound. [Yang’s four-copy certificate](https://github.com/SEKIRO-RANCE/burnside-werner-research/blob/a6473c5c624cd4b71dfc27dd0f2c6aa8b9b273ae/werner-finite-copy/paper/local_positivity.tex#L9-L25)

## Counting the blocks in Proposition 17

Choose the active-site basis with $P=\operatorname{diag}(1,1,0)$. Factor $C=UV^*$ with columns $e_i\otimes x$ and $e_i\otimes y$ in $U,V$, respectively, for $i=0,1$. For perturbations $A,B$ of the factors, write $a_{ji},b_{ji}$ for the spectator vectors in site row $j$ and internal column $i$. The physical tangent matrix is $D=AV^*+UB^*$. Its four inner blocks $D_{ij}=a_{ij}y^*+xb_{ji}^*$, $i,j<2$, vary independently in $T_{x,y}$. Its remaining possibly nonzero blocks are $D_{2i}=a_{2i}y^*$ and $D_{i2}=xb_{2i}^*$ for $i<2$.

One site acts on matrices by $R(X)=X-\operatorname{Tr}(X)I/2$, so $R(P)=-E_{22}$. Since $D_{22}=0$, the first variation at $C$ vanishes. The coefficient of $t^2$ along $(U+tA)(V+tB)^*$ is
$$
 q_4(D)+2\operatorname{Re}\langle H_4 C,AB^*\rangle.
$$
The second term pairs only the outer row of $A$ and $B$. Inside the active two-dimensional support, subtracting half the squared trace form leaves
$$
 q_3(D_{01})+q_3(D_{10})+\tfrac12 q_3(D_{00}-D_{11}).
$$
Let $K=H_3^{\Gamma_B}=(I-F/2)^{\otimes3}\succeq I/8$, where $F$ is the local swap. For each remaining outer pair $a=a_{2i},b=b_{2i}$ the total contribution is
$$
\begin{aligned}
 q_3(ay^*)+q_3(xb^*)-2\operatorname{Re}\langle xy^*,H_3(ab^*)\rangle
 &=\langle a\otimes y-x\otimes b,
          K(a\otimes y-x\otimes b)\rangle .
\end{aligned}
$$
Indeed $xy^*$ vectorizes as $x\otimes\bar y$, and the cross term becomes $\langle x\otimes b,K(a\otimes y)\rangle$ under partial transpose. The outer pair is null precisely when $a=\lambda x$ and $b=\lambda y$ for some complex $\lambda$.

The freely varying sum $D_{00}+D_{11}$ gives $2\dim_{\mathbb C}T_{x,y}=106$ real null directions. The two outer scalar matches give four more. Each of the three independent traceless inner components can range freely in the $k$-dimensional complex kernel. This proves the formula for the physical Hessian. The kernel of the factor differential consists of the changes $(A,B)=(UJ,-VJ^*)$ for $J\in M_2(\mathbb C)$, which accounts for the additional eight real directions before passing to physical matrices.

The first 110 directions form exactly the tangent to $\mathcal Z=\{P'\otimes S:P'\text{ a rank-two orthogonal projector},\ \operatorname{rank} S=1\}$. The space of nonzero spectator dyads is smooth of complex dimension 53 and the Grassmannian of active planes has real dimension four. The active rank-two projector has fixed trace, so these parameters are unique in a neighborhood. Every point of $\mathcal Z$ is critical with zero energy by the same calculation. At a point with $k=0$ the normal Hessian is positive definite. In a sufficiently small neighborhood in the rank-two manifold the Morse–Bott lemma therefore gives $q_4(C')\ge c\operatorname{dist}(C',\mathcal Z)^2$ for some $c>0$, and the local zero set is exactly $\mathcal Z$.

## Which pairs are exceptional?

Let $Z^+$ denote the Moore–Penrose inverse of a matrix $Z$. The exact incidence criterion is
$$
 k>0 \iff \exists\, Z:\quad \operatorname{rank}Z=2,\quad q_3(Z)=0,\quad
 x\in\operatorname{ran} Z,\quad y\in\operatorname{ran} Z^*,\quad
 \langle y,Z^+x\rangle=0.
$$
The compression is positive semidefinite, so a zero in $T_{x,y}$ is in its kernel. Every nonzero three-copy zero there has rank two, since partial transpose gives $q_3(uv^*)\ge\|u\|^2\|v\|^2/8$. For any matrix $Z$, membership in $T_{x,y}$ is equivalent to $(I-xx^*)Z(I-yy^*)=0$. For rank two this forces $x\in\operatorname{ran} Z$: otherwise the image of $y^\perp$ would vanish and $Z$ would have rank at most one. The adjoint gives $y\in\operatorname{ran} Z^*$. On its two-dimensional row space $Z$ is an isomorphism onto its range. The block condition now says exactly that the preimage line of $\mathbb Cx$ is the line in that row space orthogonal to $y$. This proves both implications and shows that each range line of a fixed zero determines a unique compatible corange line. The criterion uses all three-copy zeros.

To see generic strictness, map $\mathbb C^{54}$ complex linearly onto $T_{x,y}$ using the generators $e_i y^*$ and $x e_j^*$. For nonzero $x,y$ this map has a one-dimensional kernel. All entries of its pulled-back Gram matrix are polynomials in the real and imaginary parts of $x,y$. Thus $k>0$ is characterized by the vanishing of all its minors of order 53. At $x=y=|000\rangle$, $T_{x,y}$ is spanned by distinct matrix units having row or column $000$. The compression is diagonal there: unequal units in this set differ at a site whose local pairing vanishes. Its diagonal entries are at least $1/8$. The exceptional locus is consequently a proper real algebraic set, also after passing to the two spectator projective spaces.

For an exceptional example let $D_j$ be the unnormalized three-qubit Dicke vector of weight $j$, embedded in three qutrits. Take $x$ proportional to $D_1$ and $y$ proportional to $D_2$. Both spectators are entangled across every nontrivial cut. The known rank-two matrix
$$
 Z=|000\rangle\langle D_2|+|D_1\rangle\langle111|
  =\sum_{i=1}^3 P_i\otimes(E_{01})_{\{1,2,3\}\setminus i}^{\otimes2}
$$
is in $T_{x,y}$. In the displayed sum each term places $P=E_{00}+E_{11}$ at site $i$ and $E_{01}$ on the other two sites. Applying $H_3$ replaces $P$ by $-E_{22}$, so its Hilbert–Schmidt pairing with $Z$ vanishes. Exact rational elimination gives compression rank 46, hence physical nullity 152. The checker evaluates both examples from tensor products of matrix-unit entries. [Known Dicke zero](three-copy-rank-five-equality.md) · [Exact checker](../../checks/four-copy-werner/core-chart/spectator_nullity.py)

The same block count applies with active dimension $d\ge2$ and spectator Hilbert-space dimension $D$, whenever its endpoint is nonnegative at rank at most two and its partial transpose is positive definite. With the same definition of $k$, the physical nullity is $4D-2+4(d-2)+6k$: the active trace component has complex dimension $2D-1$, and there are two outer scalar matches for each of the $d-2$ remaining active-site basis vectors.
