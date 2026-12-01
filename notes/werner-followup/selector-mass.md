# A dimension-independent lower bound for the two-replica selectors

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $a$ be a unit vector in $Q\otimes H_1\otimes\cdots\otimes H_n$, where $Q=\mathbb C^2$ and its reduced operator is $I_2/2$. Thus $a$ is the vector of a two-column isometry divided by $\sqrt2$. Write $\mathrm{Sym}_r=(I+F_r)/2$ and $\mathrm{Alt}_r=(I-F_r)/2$, where $F_r$ exchanges factor $r$ in two independent copies of the whole system. Define
$$
 f_j^{\rm sel}=\mathrm{Alt}_Q\mathrm{Alt}_j\prod_{k\ne j}\mathrm{Sym}_k\, a^{\otimes2},\qquad s_j=\|f_j^{\rm sel}\|^2.
$$
The norms satisfy, for every $n\ge1$ and every finite choice of local dimensions,
$$
 \frac1{4n(1!\,2!\cdots n!)^2}\ \le\ \sum_{j=1}^n s_j\ \le\ \frac14. \tag{1}
$$
The upper bound follows because the projectors have orthogonal ranges inside $\mathrm{Alt}_Q$, whose probability is $(1-\operatorname{Tr}[(I_2/2)^2])/2=1/4$. The lower bound is $1/1{,}327{,}104$ for four physical sites. For four qutrits, if each one-site reduced density $\rho_j=\operatorname{Tr}_{Q,\ne j}|a\rangle\langle a|$ has determinant at least $\eta$, the corresponding five-replica quantity satisfies
$$
 \sum_{j=1}^4 \det(\rho_j)\,s_j \ \ge\ \frac{\eta}{1{,}327{,}104}.
$$
This inequality concerns an actual isometric frame; it holds independently of the sign of the Werner endpoint form. The numerical constant in (1) is a lower bound. [Two-site support result and moment tests](two-qubit-sites.md)

## Gaussian polynomial norm

Use independent standard complex Gaussian vectors as variable blocks, normalized by $\mathbb E zz^*=I$. For a holomorphic polynomial $p$ put $\|p\|_G^2=\mathbb E|p|^2$. If $p,h$ are multihomogeneous of block degrees $d_b,e_b$, respectively, then
$$
 \|p\|_G^2\|h\|_G^2\le \|ph\|_G^2
 \le \left[\prod_b {d_b+e_b\choose d_b}\right]\|p\|_G^2\|h\|_G^2. \tag{2}
$$
These are the blockwise Gaussian form of the classical Bombieri product bounds. For completeness, represent $p,h$ by coefficient tensors $T,U$, symmetric within each block. Gaussian moments give $\|p\|_G^2=(\prod_b d_b!)\|T\|^2$ and the analogous formula for $h$. Multiplication takes $T\otimes U$ to its orthogonal symmetrization in every block. Contractivity gives the upper estimate. For the lower estimate expand the product of symmetrizers as an average of permutations. Permutations that keep the two slot groups separate already contribute exactly $\|p\|_G^2\|h\|_G^2$ after multiplication by $\prod_b(d_b+e_b)!$. Every remaining summand is nonnegative. Indeed permutations within either coefficient tensor on each side leave the expectation unchanged. The remaining permutation exchanges equal numbers of slots of $T$ and $U$ in each block. By the swap identity its expectation in $T\otimes U$ is $\operatorname{Tr}(R_T R_U)$, where the two positive reduced operators keep exactly the exchanged slots. This proves (2), including polynomials entangled across blocks. [Beauzamy, Bombieri, Enflo and Montgomery, *Products of polynomials in many variables*](https://doi.org/10.1016/0022-314X(90)90075-3)

## A path through independent spinors

Let $g(v_1,\ldots,v_n)$ be the two-component vector obtained by contracting the physical indices of $a$ with the transposes $v_i^T$. Take independent Gaussian vectors $z_i,w_i$ at all sites and let
$$
 g_k=g(w_1,\ldots,w_k,z_{k+1},\ldots,z_n),\qquad 0\le k\le n .
$$
Denote the first coordinate of $g_k$ by $p_k$ and the $2\times2$ determinant with columns $u,v$ by $[u,v]$. The following is a polynomial identity:
$$
 [g_0,g_n]\prod_{k=1}^{n-1}p_k
   =\sum_{i=1}^n [g_{i-1},g_i]\!
       \prod_{\substack{0\le k\le n\\ k\notin\{i-1,i\}}}p_k . \tag{3}
$$
Where the first coordinates are nonzero, divide by $\prod_{k=0}^n p_k$. The resulting differences of second-to-first coordinate ratios telescope. Polynomial identity gives (3) everywhere.

Each $g_k$ has covariance $I_2/2$. In particular $\|p_k\|_G^2=1/2$. Independence of $g_0,g_n$ gives $\|[g_0,g_n]\|_G^2=1/2$ by the determinant identity $|[u,v]|^2=\|u\|^2\|v\|^2-|u^*v|^2$. In neighboring path positions,
$$
 \|[g_{i-1},g_i]\|_G^2=2^n s_i. \tag{4}
$$
To see this, the squared determinant is twice the squared antisymmetric logical projection on two copies. At each of the $n-1$ unchanged sites the Gaussian vector is used twice, and its fourth moment is $2\mathrm{Sym}$. At the changed site the two vectors are independent, giving the identity. On $a^{\otimes2}$, the simultaneous swap of all physical and logical slots has sign $+1$. The logical antisymmetric projection together with symmetric projections at the unchanged sites therefore already imposes antisymmetry at the changed site. This gives (4).

Apply the lower product estimate (2) repeatedly on the left of (3). The squared Gaussian norm is at least $2^{-n}$. On the right, each summand has block degree $j$ in $z_j$ and $n+1-j$ in $w_j$. The adjacent determinant contributes degree two at the repeated variable in each of its $n-1$ unchanged sites. All its other nonzero block degrees are one, as are all the nonzero degrees of each $p_k$. Iterating the upper estimate in (2) gives the multinomial factor
$$
 K_n=\frac{\prod_{j=1}^n j!(n+1-j)!}{2^{n-1}}
     =\frac{(1!\,2!\cdots n!)^2}{2^{n-1}}.
$$
The squared norm of summand $i$ is bounded by $K_n\,2^n s_i\,2^{1-n}=2K_n s_i$. Applying Cauchy–Schwarz to the $n$ summands in (3) yields $2^{-n}\le 2nK_n\sum_i s_i$, proving (1).

For a one-site Bell frame the exact mass is $1/4$, attaining both bounds in (1). At two sites global swap parity permits only one physical antisymmetric factor when the logical factor is antisymmetric, so the mass is always $1/4$. On the normalized binary GHZ vector of $n+1$ factors, every one of the $n$ designated patterns has probability $2^{-(n+1)}$. For the four-site frame made from a logical Bell pair at site $i$ and a balanced three-qutrit GHZ state on the other sites, only $s_i$ is nonzero. The double-antisymmetric Bell probability is $1/4$. The probability that all three GHZ swaps are symmetric is $(2+6/3)/8=1/2$, by expanding the three projectors and using purity $1/3$ for every nonempty proper reduction. This gives $s_i=1/8$.

## A cut estimate and a physical bound at parameter 0.49

Let $\Pi$ project onto the range plane of the isometric frame, and put $P=\Pi/\sqrt2$ and $\rho=\Pi/2$. Its one-site reductions are the $\rho_j$ above. For the three partitions $S|T$ into pairs of sites, let
$$
 \delta_{S|T}=\tfrac32-\operatorname{Tr}\rho_S^2-\operatorname{Tr}\rho_T^2,\qquad
 \varepsilon=\tfrac13\sum_{S|T}\delta_{S|T},\qquad
 D(a)=\sum_j \det(\rho_j)s_j.
$$
These cuts obey $\varepsilon\ge4D(a)$ for every physical frame. If $\varepsilon\ge1/25$, this follows from $\det(\rho_j)\le1/27$ and (1), which give $D(a)\le1/108<1/100\le\varepsilon/4$.

For $0\le\varepsilon\le1/25$, each cut deficit is nonnegative by the commuting swap identity, and $\delta_{S|T}\le3\varepsilon<1/4$. Put $u=2\varepsilon/(1+\sqrt{1-12\varepsilon})$. The two-smallest-cuts argument constructs a rank-two projection $\Pi'$ onto a one-site plane times three pure spectator directions, with leakage $\ell=1-\operatorname{Tr}(\rho\Pi')\le3u+4u^2$. To specify the range used here, the single-cut argument costs at most $\delta/(1+\sqrt{1-4\delta})$ on the purer side of any cut with $\delta<1/4$. For the two smallest cuts the two costs sum to at most $u$. The overlap estimate for their purer sides then gives the leakage $3u+4u^2$ whenever $u<1$ and the angle lower bound is nonnegative, as it is for the two costs of sum at most $u<1$. The smaller cutoff in the source theorem is used for its final rounded coefficient $6.003$. [Proof of the two-cut estimate](product-core-rigidity.md)

Here $\sqrt{1-12\varepsilon}\ge\sqrt{13/25}>7/10$, so $u\le20\varepsilon/17<1$ and
$$
 \ell\le\left(\frac{60}{17}+\frac{64}{289}\right)\varepsilon<4\varepsilon\quad(\varepsilon>0).
$$
For each site choose a qubit containing the local support of $\Pi'$. Its orthogonal complement has probability at most $\ell$ under $\rho_j$, so $\lambda_{\min}(\rho_j)\le\ell$. For a qutrit density operator the product of the other two eigenvalues is at most $1/4$. Thus $\det(\rho_j)\le\ell/4\le\varepsilon$. Equation (1) now gives $D(a)\le\varepsilon/4$. The case $\varepsilon=0$ follows from $\ell=0$.

For an actual four-qutrit matrix $C$ of rank at most two and unit Frobenius norm, take $\Pi$ containing its range. Substitution in the verified cut-penalty inequality at $t=49/100$ gives
$$
 q_{49/100}(C)\ \ge\ 2(\nu-e)
 +1.4\times10^{-6}\bigl(1-|\operatorname{Tr}C|^2/2\bigr)
 +1.2\times10^{-5}D(a).
$$
Here $\nu$ and $e$ are the archived trace multiplier and its verified uniform residual charge. The target value $g(t)=(1-2t)(1-t)^3$ exceeds $2(\nu-e)$ by less than $2.064\times10^{-8}$ at this parameter. Consequently $D(a)\ge43/25000$ suffices for $q_{49/100}(C)\ge g(49/100)$ with arbitrary co-range, since $(1.2\times10^{-5})(43/25000)=2.064\times10^{-8}$. This is a physical lower bound at the specified interior parameter. [Certificate and exact verifier](dual-penalties.md)
