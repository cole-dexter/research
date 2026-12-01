# The matched parity sector with no distance-three or distance-four entries

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $H=\{x\in\mathbb F_3^4:\sum_i x_i=0\}$. Rows and columns of $C$ both lie in $H$. Denote Hamming distance by $d(x,y)$, the diagonal by $g_x=C_{xx}$, and the zero-mismatch Gram matrix by $S_{xy}=(-1)^{d(x,y)}$. In the normalization $Q=16q_4$, the matched parity formula reads
$$
 Q(C)=g^*Sg+4\sum_T\left|\sum_{(x,y)\in T} C_{xy}\right|^2+8M_3+16M_4,
 \qquad M_j=\sum_{d(x,y)=j}|C_{xy}|^2 .
$$
Each $T$ is a coherent distance-two fibre: fix the ordered two mismatching letters in both words, and shift both rows and columns together along the two complementary coordinates by $(t,-t)$, $t\in\mathbb F_3$. No distance-one pair exists in $H$. [Matched-sector formula](weight-four.md#the-outstanding-equal-syndrome-sector)

**Theorem.** If $C$ has complex rank at most two and $M_3=M_4=0$, then $Q(C)\ge0$. The coherent sums in the distance-two fibres may vanish by cancellation. Thus a negative matched test must use a distance-three or distance-four entry as well as the previously required interference in the distance-two fibres. This leaves the unrestricted matched sector open. [Previous matching bound](matching-bound.md)

## Reduction to finite row and column sets

Call two words near when their distance is at most two. A nonzero entry is at a near pair by hypothesis. If every fibre has at most one nonzero entry, the earlier nuclear-norm bound gives $Q\ge0$: for $D=\{x:g_x\ne0\}$,
$$
 g^*Sg\ge2\|g\|_2^2-\|g\|_1^2,\qquad
 \|g\|_1\le\|C[D,D]\|_*\le\sqrt2\|C[D,D]\|_F .
$$
The same argument works whenever every potentially nonzero internal off-diagonal entry on $D\times D$ has no other nonzero entry anywhere in its fibre. Uniquely charged entries use distinct fibres and have coefficient four, while the bound uses only two.

Otherwise choose two nonzero entries in one fibre. Translation and permutations of the inputs' four physical coordinates reduce them to
$$
 (r_1,c_1)=(0000,1200),\qquad(r_2,c_2)=(0012,1212).
$$
Permutations of each of the two complementary pairs of coordinates adjust the signs of the two differences independently. The crossed entries are at distance four and vanish, so this pivot has rank two.

Factor $C$ through a two-dimensional complex space. Associate its nonzero rows to the kernel lines of the corresponding row functionals, and its nonzero columns to the image lines of the column factors. Every far pair forces equality of its two lines. The distinct lines of $r_1$ and $r_2$ agree, respectively, with those of $c_2$ and $c_1$. Put the occupied rows and columns in a bipartite graph with one edge for every far pair. Each connected component has a single logical line. Color the components with two colors, placing the two distinct pivot lines in opposite colors; the other components can be assigned either color, consistently when they have the same line. Rows of one color and columns of the other form a near rectangle, since any far pair would lie in one component. Interchanging the colors gives a second near rectangle. After extending each independently to a maximal near rectangle containing its pivot, the actual row and column supports lie in the *respective unions of the two row sets and the two column sets*. All cross cells of that larger row-by-column matrix remain available to the proof.

There are 1,260 maximal near rectangles with both sides nonempty. The checker produces their column sets as intersections of the near neighborhoods of rows, then restores all compatible rows. Of the 1,849 pairs extending our pivots, 1,401 are settled by an earlier one-sided result applied to one union of rows or columns: at most four words, a local support of at most two levels, a balanced sign matrix, or no triangle with edge distances $2,2,4$. Such triangles are precisely the corners in the four-row theorem. For the remaining pairs, first allow the whole intersection of the row and column unions as the putative diagonal support. If its sign matrix is balanced ($S_{xy}=s_x s_y$ for signs $s_x\in\{\pm1\}$), it is positive semidefinite. The localized nuclear test above also applies if all internal near off-diagonal entries have unique fibres. These two tests account for 384 pairs. The remaining 64 have at most five words in the intersection. Enumerate their possible exact nonzero diagonal supports $D$; at most two entries have a positive semidefinite sign matrix automatically. [Four-row and corner-free theorems](four-rows.md)

## Paying for signs from rank-two identities

For fixed $D$, the two original pivot entries and all $(x,x)$, $x\in D$, are required nonzero. For any additional candidate list of nonzero entries, build the bipartite far graph on the rows and columns so required. An entry whose endpoints belong to the same component must vanish. The checker uses failure of this necessary component test to discard impossible cells and to certify that an internal entry would be alone in its fibre if nonzero. To certify uniqueness, test the internal entry and its proposed companion *together*; if feasible companions remain, no singleton charge is claimed. Extra logical-line equalities in a particular matrix only remove options.

Write $a_x=|g_x|$. A usable unordered pair $x,y\in D$ has two potentially nonzero internal entries $C_{xy},C_{yx}$, each with a certified unique fibre. Its available energy is $4(|C_{xy}|^2+|C_{yx}|^2)$. There are two ways to use these energies.

1. If the row lines at $x,y$ are forced equal, or their column lines are forced equal, the principal two-by-two block has rank one. Then $C_{xy}C_{yx}=g_xg_y$ and its energy is at least $8a_xa_y$.
2. If $p,q\in D$ have both crossed entries forced zero, the principal pivot is the invertible matrix $\operatorname{diag}(g_p,g_q)$. For every third $z\in D$, rank two gives
   $$
   g_z=C_{zp}C_{pz}/g_p+C_{zq}C_{qz}/g_q .
   $$
   Drop any pivot index $u$ for which either factor in its term is forced zero. If the remaining index set $J$ is nonempty and all its pairs $u,z$ are usable, their combined energies are at least $8a_z\min_{u\in J}a_u$. This follows by absolute values and $2|C_{zu}C_{uz}|\le |C_{zu}|^2+|C_{uz}|^2$.

Each such inequality may be used with nonnegative weight, provided the weights spending any particular unordered pair sum to at most one. Start with the nonnegative rank-one diagonal form $|\sum_x s_x g_x|^2$ for a choice of real signs. Replacing its pair sign $s_x s_y$ by the required $S_{xy}$ costs at most $4a_xa_y$ whenever the signs differ. It suffices to pay the sum of these costs. A quick case is when every pair that needs changing is individually payable by rule 1.

The checker records, for each of the other templates, just the distance sign and five possible statuses of each unordered pair: both directions forced zero, at least one direction forced zero and the other allowed, both allowed but lacking two unique charges, both charges usable, or both charges usable with rule 1 available. After the balanced, component, nuclear and quick sign checks there are nine templates up to relabeling. All 660 distinct orderings of these labeled templates pass the following exact test. Relabel so that $a_0\le\cdots\le a_{m-1}$ and write $a_j=t_0+\cdots+t_j$ with $t_j\ge0$. Then the smaller index in $J$ realizes its minimum. Enumerate sign choices and weights in $\{0,1/4,1/2,3/4,1\}$ respecting the pair capacities. If every coefficient of $t_i t_j$ in total payment minus total cost is nonnegative, the claimed payment works throughout that order. The calculation checks all orders, including weak inequalities at ties, using only integers. This proves the theorem.

From the repository root run `python3 -BO checks/four-copy-werner/check_near_support.py`. [Exact checker](../../checks/four-copy-werner/check_near_support.py) The recorded counts are 1,260 nonempty maximal rectangles, 1,849 pivot pairs, 1,401 one-sided cases, 384 central cases, 64 cases requiring diagonal subsets, nine remaining abstract templates and 660 ordered certificates. No optimization library or external data is used.

## A constraint without the support hypothesis

For any rank-two $C$ on the matched block, the effective number of nonzero diagonal entries, $\|g\|_1^2/\|g\|_2^2$, must be strictly below $72/5$ at a negative expectation. More precisely,
$$
 Q(C)\ge (20/9)\|g\|_1^2-32\|g\|_2^2.
$$
Choose a four-word set with four unordered distance-three pairs and two distance-four pairs, for instance $\{0000,0111,1122,2202\}$. For every image $K$ under translations of $H$, coordinate permutations and negation, use $\tfrac12(\sum_{x\in K}a_x)^2\le\|C[K,K]\|_F^2$. These symmetries act transitively on the ordered pairs at each of distances three and four. For a uniform image of the quartet, the single-word inclusion probability is $4/27$; the ordered distance-three and distance-four pair probabilities are $8/(27\cdot8)$ and $4/(27\cdot6)$ respectively. Multiply the averaged inequality by 216 and rearrange to obtain
$$
 8M_3+(16/3)M_4\ge a^{\mathsf T}(4A_3+(8/3)A_4)a-16\|g\|_2^2
$$
with $A_j$ the adjacency matrix for distance $j$. On the constant character the adjacency combination has eigenvalue $48$. Its respective pairs of adjacency eigenvalues on the other characters are $(2,0),(-1,-3),(-4,3)$, so all other eigenvalues of the combination are at least $-12$. These pairs follow by summing each displacement character over the eight distance-three and six distance-four displacements. The central sign matrix has least eigenvalue $-4$. Combining both estimates gives the claim. A zero diagonal has no negative sector. [Parity spectrum](weight-four.md)

## How much far mass can a strict violation require?

Normalize $\|C\|_F=1$, let $\eta=M_3+M_4$, and suppose $q_4(C)=-v<0$ in the unscaled physical normalization. Then
$$
 \eta\ge (v/148)^6.
$$
To see this, use the balanced singular-value factorization $C=UV^*$ through two logical dimensions. Both factors have Frobenius norm at most $2^{1/4}$. Delete individual row vectors of either factor of norm less than $\delta>0$. Their contribution to that factor's Frobenius error is at most $\sqrt{27}\,\delta$. Join retained vectors on the two shores whenever their physical labels are far. Use the orthogonal line to a row vector of $U$ and the line of a row vector of $V$ as the respective projective labels. The sine of the angle across every edge is at most $\sqrt\eta/\delta^2$, by the unnormalized inner-product bound. This sine is the operator distance between the orthogonal projectors onto lines. Every component has graph diameter at most 53. Snap each line in it to the label at a common representative, preserving vector length and choosing the phase of least change. The Euclidean error for a unit vector is at most $\sqrt2$ times the projective sine distance; taking orthogonal complements on the row shore preserves that distance. The rounded factors $U',V'$ have Frobenius norms at most $2^{1/4}$, while $C'=U'(V')^*$ has rank at most two and every far entry equal to zero. The product norm inequality gives
$$
 \|C-C'\|_F
 \le 2\,2^{1/4}\sqrt{27}\,\delta+212\,\sqrt\eta/\delta^2.
$$
The proved support theorem handles $\eta=0$. Otherwise take $\delta=(13/4)\eta^{1/6}$ to bound this error by $61\eta^{1/6}$. As the unscaled Werner operator has operator norm one, $q_4(C')\ge0$ and $\|C'\|_F\le\sqrt2$ give $v\le(1+\sqrt2)61\eta^{1/6}<148\eta^{1/6}$. The bound depends on the violation magnitude and can tend to zero along a sequence approaching zero expectation.

## An explicit mass bound on a common two-dimensional space

Mishra and Senthilkumar established four-copy endpoint positivity for Hermitian rank-two operators on four qutrits and deduced it for every matrix supported on a common two-dimensional range and adjoint range. Tomar established the common-plane result in every local dimension. Both results allow unrestricted physical support. In the matched parity code, the following estimate retains positive contributions from the distance-three, distance-four and coherent distance-two sectors. [Mishra–Senthilkumar, Theorem 3 and plane-class corollary](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/four-replica-notes/FOUR_COPY_THEOREMS.md#a-plane-class-corollary) · [Tomar, Theorem 8.1](https://doi.org/10.5281/zenodo.23992370)

If there is an orthogonal projection $P$ on $\mathbb C^{H}$ with rank at most two and $C=PCP$, then
$$
 Q(C)\ \ge\ 6M_3+16M_4 +4\sum_T\left|\sum_{(x,y)\in T}C_{xy}\right|^2.
$$
In particular the conclusion applies to every normal rank-two coefficient matrix and to arbitrary two-by-two operators on any common two-dimensional subspace.

First suppose $C$ is Hermitian, allowing any rank. Write its spectral resolution as $C=\sum_p\lambda_p u_pu_p^*$. The principal minors satisfy
$$
 L_{xy}=g_xg_y-|C_{xy}|^2
 =\sum_{p<q}\lambda_p\lambda_q
 |u_p(x)u_q(y)-u_q(x)u_p(y)|^2.
$$
For each fixed pair of orthonormal eigenvectors, the squared wedge sums to two over all ordered pairs $x,y$. Therefore $\sum_{d(x,y)=3}L_{xy}\le 2\sum_{p<q:\lambda_p\lambda_q>0}\lambda_p\lambda_q$. As all odd distances here equal three, $g^*Sg=(\operatorname{Tr}C)^2-2\sum_{d(x,y)=3}g_xg_y$. Consequently
$$
 g^*Sg+8M_3\ge 6M_3+
 (\operatorname{Tr}C)^2-4\sum_{p<q:\lambda_p\lambda_q>0}\lambda_p\lambda_q
 =6M_3+2\|C\|_F^2-\|C\|_*^2 .
$$
At rank at most two the last two norms give a nonnegative difference, equal to the square of the gap between the two singular values (allowing zero).

For general $C=PCP$, write $C=H+iJ$ with $H,J$ Hermitian. Each is supported on $P$ and has rank at most two. The central quadratic form splits additively over $H,J$ since its sign matrix is real symmetric. Each $M_d$ also splits after summing both $(x,y)$ and $(y,x)$. Likewise, every near fibre occurs together with its transposed fibre, whose sums on $H,J$ are the respective complex conjugates. Thus the total coherent cost splits, and $Q(C)=Q(H)+Q(J)$. Adding the two Hermitian estimates proves the assertion.

## A condition on a single row plane

Suppose $C$ has rank two with singular values $\sigma_1,\sigma_2$. Let $u,v$ be the unit Plücker vectors of its range and adjoint range, respectively, expressed in the word-pair basis. For each unordered pair $x,y$,
$$
 \operatorname{Re}(\overline{g_x}g_y)
 -\tfrac12(|C_{xy}|^2+|C_{yx}|^2)
 \le |g_xg_y-C_{xy}C_{yx}|
 =\sigma_1\sigma_2|u_{xy}v_{xy}|.
$$
The estimate uses the triangle inequality followed by the arithmetic-geometric mean, and the identity takes the principal minor of the singular-value factorization. It follows that
$$
 Q(C)\ge |\operatorname{Tr}C|^2 +6M_3+16M_4+
 4\sum_T\left|\sum_{(x,y)\in T}C_{xy}\right|^2
 -4\sigma_1\sigma_2\sum_{x<y:\ d(x,y)=3}|u_{xy}v_{xy}|.
$$
The word ordering used to enumerate unordered pairs is arbitrary. Rank one obeys the same inequality with the last term zero.

In particular, consider any two-dimensional row-side subspace $E\subseteq\mathbb C^H$ whose Plücker coordinates at all distance-three pairs vanish. The four-copy compression to $E$ on Alice and the full physical space on Bob is positive semidefinite. Indeed any coefficient matrix with range in $E$ automatically has rank at most two. Its matched sector obeys the displayed inequality with no negative term, since its range plane is either $E$ or smaller. Both mismatched sectors have nonnegative energy by the known syndrome theorem, and the sum over the three sectors is exact. The adjoint gives the corresponding statement with the parties exchanged. [Syndrome split and mismatched-sector positivity](weight-four.md#exact-positivity-in-both-mismatched-syndromes)

For instance choose $A=\{0000,1122\}$ and let $B$ consist of every other parity word at distance different from three from both members of $A$. In lexicographic order these are $0102,0120,0201,0210,1002,1020,1212,1221,2001,2010,2112,2121,2211$. The plane can have one vector supported exactly on $A$ and a second supported exactly on $B$, with arbitrary nonzero complex amplitudes. Across the two supports there is no distance-three pair; within either support the two rows of any such minor are proportional. This construction occupies fifteen words and all three levels at all four sites. It has no product vector: a product vector supported on the parity code has a Cartesian-product support, which can contain at most one word because the minimum distance is two.
