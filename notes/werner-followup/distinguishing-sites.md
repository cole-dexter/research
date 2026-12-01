# Grouping sites that distinguish the two branches of a Werner test

Cole Dexter and GPT 6.2 Astra · [Four-copy investigation](../four-copy-werner.md)

Write a rank-at-most-two coefficient matrix as $C=a_0b_0^*+a_1b_1^*$. At a site $i$, call the branches distinguishable if the local reduced supports of $a_0,a_1$ are orthogonal, or those of $b_0,b_1$ are orthogonal. The distinguishing laboratory can differ from one site to the next. All branch vectors may be entangled across the sites of their own laboratory.

**Theorem.** At the four-copy qutrit Werner endpoint, $q_4(C)\ge0$ if two different sites distinguish the same two branches. This holds for any two-term representation with this property. In particular, if one laboratory's support plane has an orthonormal basis that is distinguishable at two sites, the other laboratory is unrestricted. The local supports of the full plane at these sites can have dimension three.

Mishra and Senthilkumar previously proved the case of two distinguishing sites in the same laboratory, with the other laboratory unrestricted. Their proof groups the sites and changes the relative branch sign. The calculation below also permits one site to be distinguished by Alice and the other by Bob. [Mishra and Senthilkumar, Theorem A₂ and Corollary B₂](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/two-sector-class/README.md#L475-L520)

**Proof.** Write $F_i$ for the interlaboratory swap, $W_i=I-F_i/2$, and use the conventions of the [local flag identity](local-flag.md). Group a set $S$ of $s$ distinguishing sites into one joint site with swap $F_S=\prod_{i\in S}F_i$. The operator inequality
$$
 W_S:=\prod_{i\in S} W_i\ \succeq\ 2^{1-s}(I-F_S/2)
$$
holds without restrictions on the local dimensions. On the sector with $k$ antisymmetric sites it reduces to $3^k\ge2-(-1)^k$. Tensor the inequality with $W_{\bar S}\succeq0$ on the other sites. It bounds both rank-one diagonal contributions from below.

The interference term uses the bra $a_0\otimes b_1$ and ket $a_1\otimes b_0$ against $W_SW_{\bar S}$. Every partial swap term that omits a site in $S$ has zero matrix element. Indeed the intervening operator is the identity on that site and the branches have orthogonal local supports in at least one laboratory. Thus only the full swap $F_S$ contributes, with coefficient $(-1/2)^s$. In the grouped problem the corresponding coefficient is $-1/2$. Multiplying by $2^{1-s}$ and giving the second branch sign $(-1)^{s-1}$ makes the two interference terms identical. Consequently, for any number of copies,
$$
 q_n(C)\ge 2^{1-s}\ q_{n-s+1,\,\mathrm{grouped}}\!
 \left(a_0b_0^*+(-1)^{s-1}a_1b_1^*\right).
$$
For $n=4,s=2$, the right-hand side is a three-copy endpoint form in dimensions $(9,3,3)$ on a matrix of rank at most two. Pad the two smaller sites to dimension nine on both sides. This preserves all partial-trace norms in the expectation and the matrix rank. Tomar’s dimension-independent three-copy theorem gives the desired sign. [Tomar, dimension-uniform three-copy endpoint](https://doi.org/10.5281/zenodo.23992387)

To see that the mixed-party case extends the same-party criterion, choose Alice's vectors as $|0\rangle_1g$ and $(|1\rangle_1h+|2\rangle_1k)/\sqrt2$. Take $g,h,k$ to be the three orthogonal phase choices of the three-qutrit GHZ state on her remaining sites. Every nonzero vector in their two-dimensional branch span has a full-rank marginal at sites 2, 3 and 4, because tracing site 1 removes all interbranch cross terms. Choose Bob's vectors in the same manner with site 2 in the distinguished role. No basis of either plane can distinguish the branches at two sites in that laboratory. The displayed choice distinguishes them at sites 1 and 2 across the two laboratories.

As an application, suppose the local coefficient matrices of $C$ have a common proper invariant subspace at each of two sites. Remove the upper off-diagonal blocks at the two sites successively by the flag argument. Removing blocks at the first site preserves the given flag at the other because it sets whole slices to zero or takes linear combinations of them. Among the joint diagonal blocks at most two can survive, since their ranks add. If two survive and occupy the same sector at either site, that site's total support has dimension at most two in both laboratories. One-site separability and three-copy positivity give the sign. Otherwise the two surviving rank-one blocks are distinguished at both sites, as required. Thus the original test has nonnegative energy in either case.

With independently chosen logical bases for the two local distinctions, a separate estimate bounds the four interference terms between diagonal and off-diagonal logical cells. If the opposite laboratory also occupies definite sectors of one local flag, all four coefficients are allowed. [Misaligned logical bases and the limit of a fixed phase comparison](misaligned-flags.md)

## A necessary overlap for each negative test

Consider an arbitrary unit test in Schmidt form $C=\sigma_0 a_0 b_0^*+\sigma_1 a_1 b_1^*$, with orthonormal branch vectors in each laboratory. For any site subset $L$ put
$$
 f_L=F(\rho^A_{0,L},\rho^A_{1,L})\,F(\rho^B_{0,L},\rho^B_{1,L}),\qquad
 F(P,Q)=\|\sqrt P\sqrt Q\|_1.
$$
If $q_4(C)=-v<0$, then for any distinct sites $i,j$
$$
 v\le \sigma_0\sigma_1 (f_{ij}+f_i+f_j).
$$
In particular, at least three of the four single-site $f_i$ must be at least $2v/3$. This holds in every Schmidt decomposition of that test.

For the bound, repeat the two-site grouping comparison with the second branch negated. The two diagonal differences are nonnegative unconditionally. On the crossed bra and ket, the discrepancy from half the grouped operator is
$$
 \left(W_i W_j+\tfrac12 (I-F_iF_j/2)\right)W_{\widehat {ij}}
 =\tfrac12(3I-F_i-F_j)W_{\widehat {ij}} .
$$
When an operator acts trivially on sites $L$, trace the two branch transition matrices over $L$. Each resulting trace norm is the root fidelity between the two reduced states on $L$. This follows by flattening the two pure states across $L$ and its complement and polar-decomposing the flattenings. Decompose both transition matrices into singular vectors. Use the positive decomposition $3I-F_i-F_j=I+(I-F_i)+(I-F_j)$. For each term after tracing out an untouched site or site pair, the product-bra/product-ket matrix elements have absolute value at most one. For the first term this follows from positivity of $W_{\widehat{ij}}$ and Cauchy–Schwarz, since its diagonal expectation on a product across the laboratories is a product-state partial-transpose test of $H^{\otimes2}\preceq I$. For a term $(I-F_i)W_{\widehat{ij}}$, positivity again gives Cauchy–Schwarz, and its partial transpose on Bob has largest eigenvalue at most one. Indeed $I-|\Omega_3\rangle\langle\Omega_3|$ has eigenvalues $1,-2$, and $H^{\otimes2}$ has spectrum contained in $[-1/2,1]$. This bound applies to mixed product states as well. The three absolute crossed terms are therefore bounded by $f_{ij}$, $f_j$ and $f_i$, respectively. Double the real interference term and use nonnegativity of the grouped form to obtain the stated inequality. Finally $f_{ij}\le\min(f_i,f_j)$ by monotonicity of fidelity under partial trace. Taking the two smallest single-site values and using $\sigma_0\sigma_1\le1/2$ gives the order-statistic bound. This is a constraint on a specified violation; it gives no lower bound independent of $v$.

[Direct physical checks with complex integer branches](../../checks/four-copy-werner/local-flag/check_grouping.py)
