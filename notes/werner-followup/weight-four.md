# The weight-four ternary parity check at the Werner endpoint

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Put H={x∈F₃⁴:Σxᵢ=0} and Hₛ={y:Σyᵢ=s}. Let C be the coefficient matrix, with rows in H, of a four-copy witness. The squared normalization of the vector and the positive global normalization of the Werner state are immaterial. Use the rescaled local witness 2I−|Ω⟩⟨Ω|, with Ω=Σₐ|aa⟩. The tensor form Q(C) splits over exact ordered mismatches (D,x_D,y_D), D={j:xⱼ≠yⱼ}; in such a sector its Gram entries are 2^|D|(−1)^dist(x,x'). This is the computational-basis sector identity given in T. S. Tomar, *Equality cases and every-copy results for the Werner endpoint inequality*, §4.2 (Hexagon 2611.00466v1). [Tomar, §4.2](https://hexagonmath.org/2611.00466v1) All entries in a sector have the same column syndrome, so Q(C)=Σₛ Q(CPₛ), where Pₛ retains columns in Hₛ. Each summand's rank is at most rank C.

## Exact positivity in both mismatched syndromes

**Theorem.** If rank C≤2 and C has rows in H and columns in Hₛ for either s=1 or s=2, then Q(C)≥0.

A sector with |D|=1 has difference y−x=seᵢ. For fixed row letter xᵢ=a there are nine participating rows R (the other three letters have a prescribed sum) and matched columns r+seᵢ, r∈R. Form the 9×9 matrix M_{ru}=C_{r,u+seᵢ}. Its rank is at most two. The original |D|=1 sector consists of its diagonal dᵣ=Mᵣᵣ, with prefactor λ=2. R partitions into three lines parallel to the vector with 1 on the three varying sites and 0 at i. Two distinct words on a line have distance three; all pairs on different lines have distance two. This holds because three nonzero ternary letters sum to zero exactly when they are all equal. Put t_L=Σ_{r∈L}dᵣ. The sector contribution is
$$
2\left(|\textstyle\sum_L t_L|^2-2\sum_L|t_L|^2+2\sum_r|d_r|^2\right).
$$

Each offdiagonal entry of M has displacement v=y−x with support three or four, so its full sector is a singleton (at most one matching site remains and its letter is forced by the row sum). Its positive weight is 2^wt(v). This entry occurs in exactly #{j:vⱼ=s} of the twelve rectangles M, one for each such j with a=rⱼ. A displacement of weight three and sum s has two letters s and one −s. A displacement of weight four and sum s has either one or four letters s. Thus splitting the singleton equally among its participating rectangles gives weight at least 4 per occurrence, that is 2λ. The remaining weight-two sectors have two matching sites of fixed sum, so all distinct pairs have distance two, and their forms are positive constant multiples of a squared absolute sum.

The total charged to M, divided by λ, is therefore at least
$$
|\textstyle\sum_Lt_L|^2-2\sum_L |t_L|^2+2\|M\|_F^2.
$$
For each line choose a phase making its trace nonnegative; their direct sum is a diagonal unitary. Trace duality and the rank bound imply Σ_L|t_L|≤||M||_*≤√2||M||_F. Also (Σ_L|t_L|)²+|Σ_Lt_L|²≥2Σ_L|t_L|², since every pairwise contribution is nonnegative. This proves the claim.

The rank cutoff is sharp in each syndrome. Select three matched positions on one line in a weight-one sector and put coefficient one at each. The Gram matrix on these entries is twice the sign matrix with unit diagonal and offdiagonal minus one, giving energy −6 at rank three.

## Positive coordinate supports of maximum size in the parity code

Sirui Lu proved the following qutrit criterion and its equivalence with separability on November 29. Our coordinate-code note gives the endpoint argument for arbitrary alphabet size. [Lu’s November 29 proposition](https://github.com/LionSR/NPTEnt/blob/e1b34c52afcc15eb095a03673eb6fbb4063023d3/docs/qutrit-werner-code-compressions.md#L7-L28) · [Coordinate-code note](../four-copy-werner-coordinate-codes.md) The compression to a set of computational Alice rows, with unrestricted Bob, is positive semidefinite precisely when every triple of rows has an even number of coordinates displaying three distinct symbols. Indeed the matched diagonal sector is a sign matrix with unit diagonal, and such a matrix is positive semidefinite exactly when all triangle sign products equal +1. Every other sector is a positive multiple of a principal submatrix of that sign matrix.

Here we classify the maximum such row sets inside the four-site parity code H. Translate one member to the origin. In the remaining 26 vertices, join u and v when an even number of their coordinates have three distinct entries among 0, u and v. A clique, together with 0, satisfies all triangle conditions: the sign on any edge is the product of the two signs to 0. Conversely, every balanced set containing 0 gives a clique. Exact maximal clique enumeration gives:

| cardinality | maximal sets containing 0 |
|---|---:|
| 5 | 50 |
| 6 | 18 |
| 7 | 7 |
| 9 | 3 |

The three sets of size nine are exactly the partitions of the four sites into two pairs, with each pair sum zero. Their translates give all maximum row sets in H: equivalently, fix the two complementary pair sums to a and −a. Run `python3 balanced_set.py` to verify all counts and the maximum-set classification. This calculation concerns computational coordinate supports on which the compressed operator is positive semidefinite for unrestricted Schmidt rank.

## The outstanding equal-syndrome sector

The [four-row proof](four-rows.md) excludes all tests with at most four occupied rows or columns. The [concentration bound](matching-bound.md) and [local zero sets](parity-zero-neighborhoods.md) constrain the other possible rank-two tests.

Only displacement zero can give an indefinite sector when s=0. Its diagonal form is K_{xy}=(−1)^dist(x,y) on all 27 words. Fourier frequencies of H are represented by w∈F₃⁴ modulo adding (1,1,1,1); if nⱼ counts occurrences of j in w, the eigenvalue is (1/3)Σⱼ(−1)^nⱼ 2^(4−nⱼ). The only negative value is −4 and occurs on 12 characters of multiplicity pattern (2,1,1). All sectors of weight two have a positive multiple of the all-ones Gram matrix on three entries. All sectors of weight three or four are positive singletons. The checker also exhibits negative unrestricted compression: the three matched diagonal entries at 0000,1110,2220, all equal to 1, contribute −3, an explicit rank-three operator.

**No witness lives entirely in the nonpositive spectral subspace.** If such a rank-two C had negative expectation, its diagonal d would be nonzero, supported in the above twelve Fourier frequencies. The positive singleton sectors force C_xy=0 whenever dist(x,y)≥3. On S={x:dₓ≠0}, join x,y when their distance is at least three. This graph must be bipartite. Indeed factor C=UV with inner dimension 2, and associate to each x the distinct ordered projective lines (ker Uₓ, span Vₓ), where Uₓ is its row and Vₓ its column. Each forbidden pair forces these two lines to swap between x and y. An odd cycle would equate them at x in contradiction with C_xx≠0. Consequently S is contained in the union of two cliques of the complementary distance-two graph. The exact checker parity_range.py enumerates its 108 maximal cliques (54 triples and 54 quadruples), producing 5,886 distinct unions. On each union the restriction of the fifteen complementary Fourier characters has full column rank modulo 7, with the primitive cubic root represented by 2. Each corresponding nonzero minor in F₇ lifts to a nonzero complex determinant by the ring map Z[ω]→F₇. A function supported there and Fourier-supported on the twelve excluded frequencies is therefore zero. This proves the obstruction. The zero-syndrome endpoint remains unresolved when positive spectral components are present.

The matched sector is nonnegative whenever all distance-three and distance-four entries vanish, including tests with destructive interference in distance-two fibres. The same proof note gives an explicit far-mass bound for a strict violation, a weighted strengthening of the known common-plane result, and a one-sided positivity test using distance-three Plücker coordinates. [Matched-sector support and mass bounds](matched-near-support.md)

A separate determinant estimate shows that a normalized negative matrix would need total absolute opposite minors greater than $10^{-6}$. The condition couples two entries that can cancel in a distance-two fibre to the two crossed entries at distance four. [Opposite-minor bound and equality cases](opposite-minors.md)

An Alice plane whose projection has diagonal $2/27$ on the parity code has a uniform physical lower bound $1/1728$ with unrestricted Bob. The proof also covers an explicit neighborhood in the full 81-dimensional Alice space. Other matched compressions stay positive for arbitrary rank on selected 18-dimensional supports. A generic 19-dimensional Alice subspace already admits all twelve negative directions by inertia when rank is unrestricted. [Uniform two-plane bound](flat-parity-planes.md) · [Fourier support classification](fourier-frames.md) · [Weighted subspaces and generic inertia](parity-subspaces.md)

The 351 coordinate-pair zeros also rule out a closed cone of certificates using bilateral filters of the three-qutrit endpoint and one- or two-copy endpoints of arbitrary finite dimension. [Proof and earlier equality inputs](bilateral-filter-cone.md)

## An exact obstruction to proving the remaining case by pinching

In logical Bell coordinates W=F₃⁶, encode the four physical Weyl offsets as (xⱼ,yⱼ), with x₄=s−x₁−x₂−x₃ and y₄=0. The spectrum with a further harmless positive factor is h(w)=Σ_{k=0,1,2}(−1)^z 2^(4−z), where z counts sites with xⱼ=0 and yⱼ+k=0. Define the positive Bell-diagonal test Y from the three eigenspaces h<0, h=0, h>0, by values (36,1,0) for s=0 and (9,2,0) otherwise. Exact enumeration gives Σ_wY(w)h(w)=−5184 while Σ_wY(w)h(w+u)≥2592 for every nonzero u∈W and every syndrome.

For any unitary U on logical Alice, write U=Σ_u α_uD_u in the orthogonal unitary Weyl basis, with Σ|α_u|²=1. Between Bell-diagonal Y and W the offdiagonal terms vanish, so tr(Y U W U†) is the mixture of the above correlations weighted by |α_u|² (tensor identities omitted). For any orthogonal resolution of Alice with projectors P_j, its pinching has corresponding nonnegative weights Σ_j|tr(D_u†P_j)/27|² summing to one, and its identity weight equals Σ_jrank(P_j)²/27². Any such resolution with identity weight at most 1/3 has nonnegative evaluation under Y, but W has negative evaluation. Thus W is outside the cone generated by these pinched images of itself and positive semidefinite remainders. In particular this rules out obtaining W by such conical combination of all equal-rank-three-way pinchings, including every Pauli second-check pinching. It is an obstruction to this proof method, not a Schmidt-rank-two counterexample.

## Reproduction

All named checkers use Python 3 standard libraries. The separate direct implementation parity_direct.py reconstructs all 531,441 entries of each of the three physical syndrome blocks from the four local Kronecker-delta factors and compares them to the sector decomposition. Run python3 parity_check.py and python3 parity_range.py from the checker directory. The first tests all twelve rectangles, every cross-charge and every weight-two sector for each nonzero syndrome, and checks all 728 nontrivial logical Weyl translations of the pinching obstruction for each syndrome. The second tests all 5,886 clique unions over the finite field. The analytic proof of nonsymmetric-syndrome positivity is independent of the computations.

Run from the repository root with Python 3.

- [parity_direct.py](../../checks/four-copy-werner/parity_direct.py) · `python3 checks/four-copy-werner/parity_direct.py`
- [parity_check.py](../../checks/four-copy-werner/parity_check.py) · `python3 checks/four-copy-werner/parity_check.py`
- [parity_range.py](../../checks/four-copy-werner/parity_range.py) · `python3 checks/four-copy-werner/parity_range.py`
- [balanced_set.py](../../checks/four-copy-werner/balanced_set.py) · `python3 checks/four-copy-werner/balanced_set.py`

In the matched block every common-plane zero has local qubit support at two or more sites. Compactness gives a nonnegative neighborhood whenever the range and adjoint-range planes are sufficiently close. The same analysis gives positivity tests under local diagonal similarity. [Common-plane zeros and diagonal filters](matched-zero-planes.md)
