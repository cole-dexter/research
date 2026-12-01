# Different local flags in different logical bases

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Let $a_0,a_1$ be orthonormal four-qutrit vectors for Alice, with their reduced supports at site $i$ in orthogonal subspaces $P_0,P_1$. Let Bob's orthonormal $b_0,b_1$ have orthogonal supports $R_0,R_1$ at $j\ne i$. Here the same letters denote the corresponding orthogonal projections. Enlarge these to orthogonal binary decompositions of the local qutrit if needed. For any complex coefficient matrix put
$$
 C=\sum_{r,s=0}^1 c_{rs}a_rb_s^*,\qquad \|C\|_F^2=\sum_{r,s}|c_{rs}|^2 .
$$
Use unnormalized $\Omega=\sum_{a=0}^2|aa\rangle$, $H_i=I-|\Omega\rangle\langle\Omega|/2$, and $q_4(C)=\langle\operatorname{vec} C,(\bigotimes_i H_i)\operatorname{vec} C\rangle$, with $\operatorname{vec}(ab^*)=a\otimes\bar b$. Write $F_i$ for the interlaboratory swap, $W_i=I-F_i/2$, and $W=\prod_i W_i$. The logical matrix of the form has entries
$$
 Q_{rs,tu}=\langle a_r\otimes b_u,W(a_t\otimes b_s)\rangle .
$$
The results use the two-distinguishing-site grouping theorem, which gives the sign for two branches distinguished at both $i$ and $j$. The laboratories distinguishing those branches may differ. [Grouping theorem](distinguishing-sites.md)

## A lower bound and its relation to known positive cases

Write $C_e,C_o$ for the sums over $r=s$ and $r\ne s$, respectively. Put $p_s=\|P_0 b_s\|\|P_1 b_s\|$, with $P_r$ acting on Bob's copy of site $i$, and $u_r=\|R_0a_r\|\|R_1a_r\|$ at Alice's site $j$. Then
$$
 q_4(C)\ \ge\ q_4(C_e)+q_4(C_o)
 -\sum_s |c_{0s}c_{1s}|p_s-\sum_r |c_{r0}c_{r1}|u_r .
$$
Both displayed parity-block energies are nonnegative by grouping. Each edge between the two blocks changes just one index. When the Alice index changes, every term omitting $F_i$ vanishes. In the remaining matrix element
$$
 Q_{0s,1s}=-\tfrac12\langle a_0\otimes P_1 b_s,F_iW_{\hat i}(a_1\otimes P_0 b_s)\rangle
$$
the projections follow by swapping at $i$. Cauchy–Schwarz for $W_{\hat i}\succeq0$, which commutes with $F_i$, gives $|Q_{0s,1s}|\le p_s/2$. Indeed, on a product of laboratory vectors the diagonal expectation of $W_{\hat i}$ is bounded by their squared product norm. Partial transpose gives $I_i\otimes\bigotimes_{k\ne i}H_k\preceq I$, since $H_k$ has eigenvalues $1,-1/2$. The other inequality $|Q_{r0,r1}|\le u_r/2$ follows by exchanging laboratories. Doubling the real cross terms gives the bound.

If each $b_s$ lies entirely in one of $P_0,P_1$ at $i$, then **$q_4(C)\ge0$ for all four coefficients**, with arbitrary Alice support at $j$. If both $b_s$ occupy the same sector, Bob's local support has dimension at most two. The corresponding one-site restriction of $H_i$ is separable, so the three-copy endpoint theorem gives the sign. [Tomar](https://doi.org/10.5281/zenodo.23992387) For completeness, after choosing local coordinates the matching $k\times k$ block, $k\le2$, is the isotropic operator $I-|\Omega_k\rangle\langle\Omega_k|/2$. For $k=2$ it is proportional to the identity on the complement of the maximally entangled vector. It is separable by the bilateral isotropic twirl of $|0,1\rangle$. For $k=1$ separability is immediate. The remaining Alice sectors carry the identity. Applying each positive product summand leaves a mixture of tests of Schmidt rank at most two on the remaining three sites.

If the two Bob sectors differ, Bob alone distinguishes his basis at both sites. Grouping the columns as $C=\sum_s(\sum_r c_{rs}a_r)b_s^*$ recovers the previously known sign directly. [Mishra and Senthilkumar, Theorem A₂](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/two-sector-class/README.md#L475-L520)

The same conclusion can be seen in the original four-cell decomposition. The local physical subspaces $P_r\otimes\bar P_t$ with $r\ne t$ are orthogonal to $\Omega$. Each is an independent identity block for $H_i$, while the span of the two matching sectors is invariant. Each unmatched block contains one logical cell, a product across the laboratories, so contributes a nonnegative energy. The matching block contains two logical cells distinguished by Alice at $i$ and Bob at $j$. Their energy is nonnegative by grouping. Exchanging laboratories gives the counterpart with the $a_r$ individually supported in Bob's flag sectors at $j$.

## Why a fixed random choice of logical phases cannot give the grouping comparison

Group $i,j$ into one site with swap $F_iF_j$, leaving the other two factors unchanged. Write $Q_g$ for the logical matrix obtained using $I-F_iF_j/2$. There is no *code-independent* positive semidefinite correlation matrix $\Gamma$ with unit diagonal such that
$$
                   Q\succeq\tfrac12(\Gamma\circ Q_g)
$$
for every physical pair of flagged codes above. This includes averages of arbitrary fixed diagonal phase changes of the four logical cells, since their phase correlations necessarily have these properties. The constant $1/2$ is the scale of the aligned two-site grouping proof.

The following examples specify sites $i,j$ in that order. At the remaining two sites take the same fixed Alice vector $|0\rangle$ for all branches and the same fixed Bob vector $|1\rangle$ for all branches. Each spectator contributes a factor one.

* Fix $s\in\{0,1\}$. Choose $a_r=|r,s\rangle$ and $b_t=|+,t\rangle$, $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$. For both cells $(0,s),(1,s)$ the diagonal of $Q$ is $3/8$, exactly half the grouped diagonal $3/4$. Their physical off-diagonal entry is $-1/8$ and the grouped one is $-1/4$. A PSD difference with zero diagonal at those cells has zero off-diagonal there, forcing $\Gamma_{0s,1s}=1$. Interchanging the laboratories and the sites gives $\Gamma_{r0,r1}=1$ for each $r$.
* Thus in any Gram representation of $\Gamma$, all four unit vectors agree by connectedness of these four edges, and every entry is $1$. Now choose $a_r=|r,r\rangle$ and $b_s=|s,s\rangle$. At cells $00,11$ the physical diagonals are $1/4$, exactly half the grouped diagonals $1/2$. The physical off-diagonal entry is $+1/4$, from the double swap, and the grouped entry is $-1/2$. Zero slack on the two diagonals forces $\Gamma_{00,11}=-1$, a contradiction.

The sign for general misaligned flags remains open. The obstruction applies to the stated comparison with a fixed phase distribution.
