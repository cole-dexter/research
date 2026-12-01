# A five-replica test for the known four-copy Werner zero planes

Cole Dexter and GPT 6.2 Astra · [Four-copy investigation](../four-copy-werner.md)

The range planes of the known rank-two zeros admit a single nonnegative polynomial test. It detects a qubit-supported logical plane tensored with an arbitrary fixed spectator, even when the spectator is entangled across several qutrits. This identifies a quantitative inequality whose proof would settle both four-copy endpoint positivity and the stronger zero-classification conjecture. The inequality for arbitrary planes remains open. Mishra and Senthilkumar gave the known zeros, conjectured that these exhaust all four-copy zeros and proved that this classification implies positivity. [Primary source, §8 and Corollary 21](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L1049-L1087)

## The observable

For a two-plane $L$ with orthonormal basis $u_1,u_2$, form the unit vector $a=(|1\rangle u_1+|2\rangle u_2)/\sqrt2$. Let $\rho_i$ be its one-site marginal on physical qutrit $i$, tracing out the logical register and the other qutrits. On two replicas let $S_k^\pm=(I\pm F_k)/2$, where $F_k$ exchanges the replicas at register $k$. Put
$$
 w_i=\left\|S_{\rm log}^- S_i^-\prod_{k\ne i} S_k^+\,a^{\otimes2}\right\|^2,
 \qquad D(L)=\sum_{i=1}^4 (\det\rho_i)\,w_i.
$$
The product ranges over the other three physical sites. Changing logical basis acts by the same logical unitary on both replicas and preserves every $w_i$. The $w_i$ and $D$ are invariant under physical local unitaries. The determinant equals $\operatorname{Tr}(\mathrm{Alt}_{3,i}\rho_i^{\otimes3})$, since the antisymmetric cube of a qutrit is a line. Here $\mathrm{Alt}_{3,i}$ is the orthogonal projector. Realize this factor on three further replicas of $a$. Thus $D$ is the expectation of an explicit positive operator on five identical replicas and has bidegree $(5,5)$ in the normalized frame.

**Proposition.** $D(L)=0$ exactly when $L=g\otimes L'$ on a partition of the four physical sites, where $g$ is a fixed pure spectator on one part and $L'$ is contained in a product of local subspaces of dimension at most two on the other. The spectator part can be empty.

**Proof.** Write the coefficients of the two basis vectors as multihomogeneous forms $p(z),q(z)$ of degree one in each site's three variables. Extract their greatest common divisor $g$ and write $p=gr$, $q=gs$, with $r,s$ coprime. The factors can be taken multihomogeneous. The degree-one condition partitions the sites between $g$ and the pair $r,s$. Call the latter sites active. There is at least one, since $p,q$ are independent.

The logical antisymmetrizer extracts the wedge of the two columns. For each $k\ne i$, tensors $z_k\otimes z_k$ span the symmetric square at site $k$. Pairing the projected wedge with all such tensors leaves the exterior product of the two conditional coefficient vectors at $i$. Thus $w_i=0$ exactly when every two-by-two minor of those vectors vanishes identically. Over the rational function field in the variables off $i$, this says that the two nonzero linear forms at $i$ are proportional. Equivalently $p/q=r/s$ is independent of the variables at $i$. To see that this makes $i$ passive, express $r/s=f/h$ with $f,h$ polynomials off $i$. In the full polynomial ring $rh=sf$ and coprimality imply that $r$ divides $f$ and $s$ divides $h$. Both $r,s$ therefore have degree zero at $i$. The converse follows by cancellation of $g$. This proves $w_i>0$ exactly at active sites.

The sum defining $D$ has nonnegative terms. It vanishes precisely when the marginal has rank at most two at every active site. The local support of each column is then contained in the range of that marginal. This puts $L'$ inside the stated product of qubits. Conversely, in any such factorization every active site lies among the qubit sites, so each summand vanishes. $\square$

## A global inequality equivalent to four-copy zero classification

Write $q(C)$ for the endpoint form on matrices and $m(L)$ for its minimum over $\|C\|_F=1$ with range inside $L$. Every such $C$ has rank at most two. The proposition and the known partner classification imply the following equivalence.
$$
 \text{Every rank-two zero belongs to the known families}
 \quad\Longleftrightarrow\quad
 \exists c>0,\ N\in\mathbb Z_{>0}\quad
 m(L)\ge cD(L)^N\quad\text{for all complex two-planes }L .
$$

For the forward implication, suppose classification holds. On any range plane admitting a negative test, the unit sphere of matrices with range inside it also contains a rank-one test of positive energy. Indeed every unit rank-one test has expectation at least $2^{-4}$ by partial transpose and $I-F/2\succeq I/2$. A path in this sphere from the negative to the positive test gives a rank-two zero of range exactly $L$. Classification would put $L$ in the family from the proposition, on which the entire compression is positive semidefinite. This contradiction excludes negative tests. At every zero we now have $D(L)=0$. Apply the compact semialgebraic Łojasiewicz inequality to the nonnegative polynomials $q(AB^*)$ and $D(A)$ on the compact real algebraic set $A^*A=I_2$, $\|B\|_F=1$. Here $D(A)=D(\operatorname{ran}A)$ and $\|AB^*\|_F=1$. The zero-set inclusion gives $D(A)^N\le Kq(AB^*)$ for some positive integer $N$ and $K>0$. Minimize over $B$. For the converse the inequality gives global nonnegativity. Every zero has range of the indicated class, and on that range the known arbitrary-partner kernel classification gives precisely the spin-flip wedge with spectator factors. This proves the equivalence. [Known partners and positive compression](qubit-plane-neighborhoods.md) · [Bochnak, Coste and Roy, *Real Algebraic Geometry*, §2.6](https://doi.org/10.1007/978-3-662-03718-8)

There is an unconditional constraint on a counterexample. The family $D=0$ is compact, and every plane in it has a neighborhood of positive-semidefinite compressions. If negative tests exist, compactness gives $D(L)\ge\epsilon>0$ on their range planes, and separately on their co-range planes by adjoint symmetry. This argument supplies neither a numerical $\epsilon$ nor a positive lower bound for $m$ wherever $D>0$.

## What two-replica tests see in an ensemble of exact zeros

For the equally weighted four-site mixture of projector–GHZ zeros, only the active physical site $i$ has $w_i>0$. Its logical Bell pair has probability $1/4$ of antisymmetry on both registers. For the other three sites the probability of three local symmetric outcomes on two GHZ copies is the sum of the eight reduced purities divided by eight, or $(2+6/3)/8=1/2$. Hence $w_i=1/8$. The active determinant is zero and all other determinants are $1/27$. For each fixed site $j$, $\mathbb E[(\det\rho_j-\eta)w_j]=-\eta/32$. The quadratic tests making up $w_j$ thus detect this exact zero ensemble for every $\eta>0$, including thresholds where all affine-linear localizing tests pass. More generally $\sum_i w_i>0$ pointwise on every plane. An ensemble of known zeros cannot satisfy all four weighted conditions at any positive common threshold because $\mathbb E D=0$. Imposing a positive determinant at every site would require an additional hypothesis about negative states. The single condition $D\ge\epsilon$ above applies to all of them. [Affine tests and the GHZ ensemble](two-qubit-sites.md) · [Exact four-anchor and full-rank example checks](../../checks/four-copy-werner/first-loss/check_five_replica.py)

## An explicit qutrit bound at an interior first loss

For every four-qutrit isometric frame,
$$
\sum_i w_i\ \ge\ 5/123.
$$
Here is a two-replica proof. Twirl the density matrix of $a^{\otimes2}$ by $U\otimes U$ at each logical and physical site, using independent Haar unitaries, and average over permutations of the four physical sites. These operations preserve separability between the two replicas. The result is diagonal in the products of normalized local swap projectors. Let $p_k$ be the probability of exactly $k$ antisymmetric physical sites. Global swap symmetry forces the logical swap to have sign $(-1)^k$. Hence the twirled state is specified by the five $p_k$, with $\sum p_k=1$, $p_1+p_3=1/4$, and $p_1=\sum_i w_i$. The second identity uses the logical marginal $I_2/2$.

Transpose the entire second replica. Positivity is preserved because the state was separable between replicas. If a local factor has dimension $d$ and swap sign $s$, its normalized swap projector after transposition has eigenvalue $(1+s d b)/(d(d+s))$ on Bell flag $b$, with $b=1$ on the maximally entangled line and $b=0$ on its complement. Multiplying these eigenvalues and averaging over equally likely sign patterns of a fixed size gives ten inequalities, indexed by the logical Bell flag and the number of physical Bell flags. For $(0,1),(0,2),(1,0)$ the eigenvalues, after a common positive rescaling, are $R_1p,R_2p,R_3p$ with rows
$$
 (4,15,4,-12,-32),\qquad(16,24,-8,-48,64),\qquad(3,-6,12,-24,48).
$$
Their nonnegativity gives the bound through the identity
$$
 738p_1=-128\sum_k p_k+632(p_1+p_3)+14 R_1p+3 R_2p+8 R_3p\ \ge\ 30 .
$$
The probability vector $(22/41,5/123,15/82,103/492,5/164)$ satisfies all ten inequalities and attains this bound in the relaxation. Whether a physical frame attains it is unknown. The exact checker derives the rows from the local projectors. A separate Gaussian argument gives a positive constant independent of the local dimensions for any number of sites. At $t=0.49$ a further cut estimate certifies the product lower bound for any plane with $D\ge 43/25000$. [Exact rational checker](../../checks/four-copy-werner/first-loss/check_selector_ppt.py) · [Dimension-independent theorem](selector-mass.md)

Suppose an unrestricted negative endpoint witness exists. At an interior first loss $t<1/2$, choose a unit matrix $C$ of zero energy. Write $b=(1-2t)(1-t)^3$ and $x=b/[2(1-(1-t)^4)]$. On each site the one-site marginal of $CC^*$ is at least $bI$ and $\|C\|_{\rm op}^2\le1-(1-t)^4$, by the first-variation bounds. With $L=\operatorname{ran}C$ we have $CC^*\preceq\|C\|_{\rm op}^2 P_L$. Thus the physical one-site marginals of $P_L/2$ are at least $xI$. The three eigenvalues sum to one, which gives $\det\rho_i\ge x^2(1-2x)$ by writing each eigenvalue as $x$ plus a nonnegative number. The same argument applies to $C^*$. Consequently each of the two support planes must satisfy
$$
D(L)\ \ge\ \frac{5}{123}x^2(1-2x).
$$
This is an explicit necessary condition for the zero at the interior parameter. Its right side tends to zero at the four-copy endpoint. [First-loss parameter and filter bounds](first-zero.md)

## An explicit search region for a violation of prescribed magnitude

Let $-V<0$ be the unrestricted minimum at the endpoint. Then there exists a single unit rank-two matrix $C_*$ satisfying all three conditions
$$
q_{1/2}(C_*)\le -V/12,\qquad
\rho_i\succeq (V/24)I\quad (i=1,\ldots,4),\qquad
D\ge 5V^2/212544.
$$
The last two conditions hold on both of its support planes, with the trace-one marginals of the normalized plane projector. This statement selects one witness from a hypothetical violation. The optimizing endpoint matrix itself need not satisfy the estimates proved here.

Indeed, take $C_*$ at the first loss and let $\Delta=1/2-t$. Throughout $1/3\le s\le1/2$ the eigenvalues of $M(s)$ in its fixed Bell sectors are $(1-3s)^j$ for $0\le j\le4$. Their derivatives have absolute value at most $3$, since $j(1/2)^{j-1}\le1$ for $1\le j\le4$. An endpoint minimizer has nonnegative energy at $t$. The norm estimate $\|M(1/2)-M(t)\|\le3\Delta$ therefore gives $V\le3\Delta$. At $C_*$ the partition comparison yields $0=q_t(C_*)\ge b+h(t)q_{1/2}(C_*)$, where $0<h(t)=4t(1+2t^2)/3\le1$. Since $b=2\Delta(1-t)^3\ge\Delta/4$, the endpoint energy of $C_*$ is at most $-V/12$. The marginal bound just obtained gives $x\ge b/2\ge V/24$. Its trace-one normalization forces $x\le1/3$, hence $x^2(1-2x)\ge V^2/1728$. Multiplying by $5/123$ gives the stated bound. [Partition comparison on the same test matrix](sharp-curve.md) · [First-loss stationarity](first-zero.md)

In particular, to exclude every violation of size at least a specified $v>0$, it suffices to rule out physical witnesses of energy at most $-v/12$ with the two explicit marginal and observable bounds evaluated at $v$. This gives a test for the endpoint to any prescribed additive tolerance. Passing a single tolerance still leaves smaller violations possible. A proof for all $v>0$ would resolve endpoint positivity without assuming that the known zeros exhaust the zero set. [Moment blocks for a prescribed cutoff](five-replica-face.md)
