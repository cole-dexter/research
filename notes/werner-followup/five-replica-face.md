# The exact face for one transposed slot of a five-replica frame moment

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

The five-replica observable $D$ vanishes on the known zero planes. Adding a cutoff $D\ge\epsilon$ to a moment relaxation raises two distinct questions. Can the frame moments be strictly feasible, and can their Werner objective be bounded below? We determine the smallest positive-semidefinite face containing the physical moments for one partial-transpose block. Its relative interior is attained on every nonempty open cutoff. The sign of the objective remains open. [Definition of $D$ and its zero set](five-replica.md)

## The frame moment and its exact kernel

Set $d=3^4=81$, $V=\mathbb C^{d\times2}$ and $N=\dim_{\mathbb C}V=162$. A frame $A$ satisfies $A^*A=I_2$, and $a=\operatorname{vec}(A)/\sqrt2$. Use the standard matrix-entry basis for complex conjugation and transposition. For any probability measure on frames set
$$
 X_{5,0}=\mathbb E[(aa^*)^{\otimes5}].
$$
Transpose **all five local registers in the last replica** as one operation $\Gamma_1$. The subscript counts the transposed replicas. The physical matrix $X_{5,0}^{\Gamma_1}$ is the Gram moment of $a^{\otimes4}\otimes\bar a$, with natural support $\operatorname{Sym}^4(V)\otimes\bar V$. Testing a kernel vector amounts to evaluating a polynomial $P(A,\bar A)$ homogeneous of bidegree $(4,1)$. The factor $1/\sqrt2$ has no effect on its zero set.

More generally let $k\ge1$ count the untransposed slots. On $\operatorname{Sym}^k(V)\otimes\bar V$, the universal kernel of the normalized frame evaluation consists exactly of
$$
 P(A,\bar A)=\sum_{j=1}^3 h_j(A)\operatorname{Tr}(\bar A^{\mathsf T}A T_j),
$$
where $T_1,T_2,T_3$ are a complex basis of traceless two-by-two matrices and the $h_j$ are arbitrary homogeneous holomorphic polynomials of degree $k-1$. The representation is unique. These polynomials also give the exact kernel for every individual moment measure whose support contains a nonempty relatively open subset of the frame manifold.

**Proof.** Write $P(A,B)=\sum_{p,\ell}\Psi_{p\ell}(A) B_{p\ell}$ on independent $d\times2$ complex matrices, with $\Psi$ homogeneous of degree $k$. A vector is in the kernel of the moment precisely when its nonnegative squared evaluation integrates to zero, hence when the evaluation vanishes on the support. Vanishing on a nonempty open set of frames implies vanishing on the whole connected complex Stiefel manifold by the identity principle for real-analytic functions. Here the manifold is $U(d)/U(d-2)$ viewed as a real-analytic space.

Take the two standard columns as $A_0$. The orbit of $(A_0,A_0)$ under $(A,B)\mapsto(GA,G^{-\mathsf T}B)$, $G\in GL_d(\mathbb C)$, consists of all $B^{\mathsf T}A=I_2$. Indeed one can extend the columns of $A$ by a basis of $\ker B^{\mathsf T}$ to construct $G$. For unitary $G$ the second factor equals the conjugate of the first. The unitary group is Zariski dense in $GL_d(\mathbb C)$: a regular function vanishing on the unitaries also vanishes on $U\exp(zK)$ for any unitary $U$, skew-Hermitian $K$ and complex $z$, by one-variable analytic continuation. Polar decomposition covers every invertible matrix this way. It follows that $P(A,B)=0$ for every $B^{\mathsf T}A=I_2$.

Fix full-rank $A$. Homogeneity in $B$ and continuity now give vanishing on the entire linear space $B^{\mathsf T}A\in\mathbb C I_2$, including scalar zero. The annihilator of this space under the entrywise bilinear pairing consists of exactly the matrices $A T$ with $\operatorname{Tr}T=0$: the map $B\mapsto B^{\mathsf T}A$ is onto, and $\sum_{p,\ell} (AT)_{p\ell}B_{p\ell}=\operatorname{Tr}(B^{\mathsf T}AT)$. Thus $\Psi(A)=A T(A)$ for a unique traceless matrix $T(A)$. Its entries are polynomials. To see this, solve for $T$ in the row pairs $(1,2)$ and $(3,4)$ separately. Cramer's rule gives the same rational entries in the localizations at the two indicated maximal minors. The minors are coprime because they involve disjoint sets of indeterminates. In the polynomial unique-factorization domain the intersection of these two localizations is the polynomial ring. Scaling $A$ shows $T$ is homogeneous of degree $k-1$. Decomposition in the basis $T_j$ gives the formula, and the polynomial identity extends to all $A$. Conversely each displayed polynomial vanishes because $A^*A=I_2$. If such an expression vanishes identically in independent $A,B$, then $A\sum_j h_j(A)T_j=0$. Full column rank on a dense set proves uniqueness. $\square$

For five replicas $k=4$. The three free cubics give complex nullity $3\binom{164}{3}=2{,}165{,}292$. The natural support has dimension $162\binom{165}{4}=4{,}823{,}187{,}930$, leaving $4{,}821{,}022{,}638$ dimensions before local symmetry reduction. An ensemble obtained by conditioning Stiefel Haar probability on a nonempty relatively open set $D>\epsilon$ is strictly positive on this quotient. The ordinary $X_{5,0}$ is strictly positive on $\operatorname{Sym}^5(V)$ for the same ensemble: a holomorphic polynomial vanishing on these frames vanishes on all full-rank matrices by the unitary-density argument applied to the first two columns. For example the existing integer frame has $D=25/5832$, so every $0<\epsilon<25/5832$ gives such an open set. These are strict-feasibility statements for the two indicated blocks. Additional partially transposed blocks can have their own faces. [Exact frame calculation](../../checks/four-copy-werner/first-loss/check_five_replica.py)

## Sizes of the ordinary five-slot Schur blocks

For size estimates write $X_{r,s}=\mathbb E[(aa^*)^{\otimes r}\otimes(bb^*)^{\otimes s}]$ with $r+s=5$. Here $a,b$ use the coefficient convention of $C=AB^*$, so the same local unitaries act on their slots. In a formulation using a conjugate right-hand ket, conjugate that ket back before applying the following counts. The table concerns the ordinary, untransposed blocks in the common representation. Average over local $U(3)^4\times U(2)$ and permutations of the four physical sites. The separately symmetric slots select the invariants of $H=S_r\times S_s$ acting diagonally on the five local Specht factors. For four physical partitions $\lambda_i$ of 5 of length at most three and a logical partition $\mu$ of length at most two, the multiplicity is
$$
 m=\frac1{|H|}\sum_{\pi\in H}\chi_\mu(\pi)\prod_{i=1}^4\chi_{\lambda_i}(\pi).
$$
Sort the four physical partitions to take one from each site-permutation orbit. This gives $\binom{8}{4}\cdot3=210$ index choices. The counts below omit zero multiplicities and leave the stabilizers of repeated physical partitions unreduced. The final column sums $m(m+1)/2$ for the real-symmetric form obtained by averaging with complex conjugation when the constraints and objective have that symmetry.

| Slots $(r,s)$ | Nonzero index choices | Largest $m$ | Real-symmetric entries |
|---|---:|---:|---:|
| $(5,0)$ | 190 | 56 | 25,356 |
| $(4,1)$ | 204 | 272 | 610,253 |
| $(3,2)$ | 208 | 544 | 2,428,911 |

For reproduction the conjugacy types in order are $1^5,2\,1^3,2^2 1,3\,1^2,3\,2,4\,1,5$. The five character rows are

| Partition | $1^5$ | $2\,1^3$ | $2^2 1$ | $3\,1^2$ | $3\,2$ | $4\,1$ | $5$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $(5)$ | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| $(4,1)$ | 4 | 2 | 0 | 1 | −1 | 0 | −1 |
| $(3,2)$ | 5 | 1 | 1 | −1 | 1 | −1 | 0 |
| $(3,1,1)$ | 6 | 0 | −2 | 0 | 0 | 0 | 1 |
| $(2,2,1)$ | 5 | −1 | 1 | −1 | −1 | 1 | 0 |

Use the first three rows for the logical partition. The type counts in the three subgroups are respectively $(1,10,15,20,20,30,24)$, $(1,6,3,8,0,6,0)$ and $(1,4,3,2,2,0,0)$. In all three cases four copies of $(3,1,1)$ with logical partition $(3,2)$ attain the largest block. Coupled moment constraints, additional partial transposes and possible stabilizer reductions affect the cost of an actual solver run.

## What a cutoff certificate would establish

Write $K_D$ for the five-slot operator with $\langle a^{\otimes5},K_D a^{\otimes5}\rangle=D(A)$. In a five-total-slot moment model the necessary cutoff constraint $\operatorname{Tr}(K_DX_{5,0})\ge\epsilon$ imposes $\mathbb E D\ge\epsilon$. An ensemble supported on $D\ge\epsilon$ satisfies it, as do mixtures with some mass below the cutoff and enough mass above. The first right-vector-valued localizing condition $\mathbb E[(D-\epsilon)bb^*]\succeq0$ uses the common six-slot moment $X_{5,1}$, together with its marginal $X_{0,1}$. Its entries have bidegree $(5,5)$ in $a$ and $(1,1)$ in $b$. A scalar cutoff imposed on a separately chosen ensemble of frames would not condition the coupled Werner test.

A verified nonnegative lower bound on a relaxation containing every physical pair with $D\ge\epsilon$ would certify that particular region. Strict positivity of the objective there would additionally exclude zeros in the region. Neither follows from the strict feasibility of the frame blocks. The known neighborhoods give an existential lower cutoff for hypothetical endpoint violations. To cover the endpoint with a single numerical cutoff one would also need to verify positivity below the chosen value. A different route applies at prescribed accuracy. For each $v>0$ a violation of magnitude at least $v$ supplies a physical witness with energy at most $-v/12$ and $D\ge5v^2/212544$ in both laboratories. The cutoff in this statement tends to zero with $v$. [Proof of the explicit search-region bounds](five-replica.md#an-explicit-search-region-for-a-violation-of-prescribed-magnitude)
