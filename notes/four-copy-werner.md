# Four-copy Werner positivity on all two-check qutrit stabilizer codes

Cole Dexter and GPT 6.2 Astra · Technical note · December 1, 2026

**Theorem.** Let $Q$ be any joint eigenspace of two independent commuting four-qutrit Pauli checks. If Alice's support lies in $Q$, the four-copy qutrit Werner endpoint has nonnegative partial-transpose expectation on every vector of Schmidt rank at most two. Bob's support is arbitrary. This covers every two-dimensional subspace of each nine-dimensional $Q$, including subspaces whose vectors are not stabilizer states.

The full four-copy endpoint allows arbitrary choices of Alice's support and remains open. The result here includes the one-logical-qutrit case because a code with three independent checks lies inside a code defined by any two of them. Local one-qutrit unitary images of the checked spaces also satisfy the theorem, by the covariance described below.

A two-plane whose projection has constant diagonal on the 27-word parity code admits a strictly positive energy bound of $1/1728$, with all of Bob's physical space unrestricted. The proof gives a neighborhood in the full physical Alice space and exact limits for several higher-rank tests. [Two-plane bound](werner-followup/flat-parity-planes.md) · [Matched parity results](werner-followup/weight-four.md) · [Priority review](werner-followup/priority-review.md)

Every negative physical rank-two test would have to occupy all three points of an affine line in the nine collective Weyl charges, in every local choice of qutrit bases. We prove nonnegativity for all line-free supports. Within those supports, zero energy requires an opposite pair of charges. The endpoint is nonnegative for every complex rank-at-most-two collective matrix tensored with an arbitrary residual dyad. The proof certifies both kinds of charge line and extends to all nine charges. [Theorem and exact certificates](werner-followup/collective-product.md) [Physical theorem and Lean scope](werner-followup/charge-support.md) · [Pair certificates and the three-charge obstruction](werner-followup/charge-pairs.md)

In the equivalent dual problem every violating matrix would have rank at least six and break collective Weyl symmetry on both sides by a trace-norm distance of at least $1/9$. Rank six already permits equality. The sharp ratio is $7/8$ in the neutral collective charge and $11/12$ in each nonneutral charge. It is $7/8$ on the globally $SU(3)$-invariant subspace. [Dual rank proof](werner-followup/dual-low-rank.md) · [Weyl bounds](werner-followup/weyl-dual.md) · [Invariant maximum](werner-followup/singlet-dual.md) · [Local projections](werner-followup/dual-flags.md)

With five occupied charges, a matrix using two crossing lines and more than one residual dimension on **each** side has normalized energy at least $1/400$. On a single matched parity block, nonnegativity holds when every occupied entry has Hamming distance zero or two, even with cancellation among distance-two entries. A separate four-party determinant test has an exact negative state in its fully PPT relaxation. [Five-charge theorem](werner-followup/five-charges.md) · [Matched support proof](werner-followup/matched-near-support.md) · [Determinant countermodel](werner-followup/determinant/dyad-determinant.md) · [Limits of charge reductions](werner-followup/line-obstructions.md) · [Residual extension countermodel](werner-followup/residual-extension.md)

Classifying the zeros for an arbitrary collective factor and residual dyad gives a uniform open neighborhood of this entire family in the physical rank-two manifold. The known neighborhood theorems for projector and signed GHZ zeros supply the final step. [Classification and neighborhood](werner-followup/collective-factor-neighborhood.md) · [Flagged relaxation](werner-followup/common-flag.md) · [Filtered determinant obstruction](werner-followup/determinant/filtered-cone.md)

## Unrestricted four-copy minimum below the endpoint

For every $0\le t\le487/1000$, the exact minimum of the four-copy expectation on unit vectors of Schmidt rank at most two equals $(1-2t)(1-t)^3$. For positive $t$ in this interval the only minimizers use a two-dimensional projector on one qutrit and three matched pure spectators, up to phase and site permutation. The proof uses Tomar’s rational certificate at $t=49/100$, two nearly saturated bipartitions and an explicit neighborhood in which the endpoint is nonnegative. Positivity alone is known through $t=0.49791143285$. The unrestricted sign at $t=1/2$ remains open. [Sharp bound, proof and verification](werner-followup/sharp-curve.md) · [Earlier positivity result](four-copy-werner-margin.md)

At the endpoint, an open neighborhood of every plane with local qubit support at **any two of the four sites** is safe for arbitrary partners in the other laboratory. The proof first removes the genericity restriction for four local qubit supports, then applies the known two-copy zero classification to reduce to two supported sites. Its radius for this larger family is existential. [Two-site theorem](werner-followup/two-qubit-sites.md) · [Neighborhood proof and earlier results](werner-followup/qubit-plane-neighborhoods.md) · [Five-replica characterization of known zero planes](werner-followup/five-replica.md)

At $t=1/2$, a plane on either side containing any four-qutrit stabilizer state, or a local-unitary image, has nonnegative expectation for all vectors on the other side. An independent matrix calculation checks the Fourier decomposition underlying the seven stabilizer classes. [Stabilizer theorem and checks](werner-followup/stabilizer-anchors.md)

Two sites can also distinguish the branches of a rank-two test, with Alice making one distinction and Bob the other. Grouping these sites proves endpoint positivity in that case. For a single common invariant subspace, a separate reduction expresses the unresolved case in terms of a rank-three three-copy matrix. Its most negative spectral states cannot yield a four-copy counterexample, and an exact certificate excludes every complex filter in a spin-equivariant family. [Mixed-party grouping](werner-followup/distinguishing-sites.md) · [Local flag problem](werner-followup/local-flag.md) · [Rank classification](werner-followup/low-rank-kernel.md)

## Endpoint and earlier results

Write $|\Omega\rangle=\sum_{j=0}^2|j,j\rangle$ and $H=I-|\Omega\rangle\langle\Omega|/2$. Up to a positive normalizing scalar, $H$ is the partial transpose of the qutrit Werner state $I-F/2$, where $F$ swaps the two qutrits. The theorem concerns $H^{\otimes4}$ across the cut from Alice's four qutrits to Bob's four qutrits. Each factor is invariant under $U\otimes\overline U$ for any unitary $U$.

Mishra and Senthilkumar give the general Bell spectrum of a stabilizer-code compression in Proposition 14(a) of their compression notes. They also establish separability for the specific four-qutrit distance-two code in Proposition 14(c), and for the three-qutrit code used below in Proposition 12. Their proof of Theorem 14 in their support-and-projector notes gives the separable compression for even repetition blocks. The present calculation combines these inputs with a classification of all two-check generator profiles and a Schmidt-overlap test on each remaining sector. [Compression notes, Propositions 12 and 14](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/compression-notes/NOTES.md) · [Support and projector notes, proof of Theorem 14](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md)

The one-, two- and three-copy endpoints used in the reductions hold without support restrictions. Tomar's Theorem 1.1 gives the three-copy result; his Theorem 1.2 and Lemma 2.3(b) also imply the two-copy inequality. [Tomar, *Undistillability of Werner states from three, four and five copies*](https://doi.org/10.5281/zenodo.23992387)

The original physical question asks whether four copies of the normalized state $(2I-F)/15$ can yield a distillable pair of qubits. A negative Schmidt-rank-two expectation is sufficient. An unrestricted proof of nonnegativity would establish four-copy undistillability. This state has swap expectation $-1/5$. Lu’s all-copy qutrit theorem covers $-1/1850\le f<0$, a different interval. The literature review records older claims, their status, and overlaps with the supporting work. [Lu’s exact theorem](https://github.com/LionSR/NPTEnt/blob/a389bc04faa419705c00e30897b3fdb9835a8c00/NPTEnt/NPTDimensions.lean#L71-L82) · [December 1 priority review](werner-followup/priority-review.md) [Foundational distillation criterion](https://doi.org/10.1103/PhysRevA.61.062312) · [Faisal’s dimension-eight preprint](https://arxiv.org/abs/2611.34921)

A separate full solution from this investigation concerns a single pair of physical or encoded qutrits. Its probability test determines the exact boundary for Schmidt number three in a Weyl–Bell-diagonal state. [Paper, proofs and scope](../papers/qutrit-bell-schmidt-number.md)

## The finite normal forms

Use Pauli labels $(x,z)\in\mathbb F_3^2$ for $X^xZ^z$ up to phase. Choose an ordered basis $g,h$ for the two-check group $S$ of labels. Independence gives $|S|=9$, and commutation says that $\sum_i\det(g_i,h_i)=0$ in $\mathbb F_3$. Different eigenvalues of the same checks give Pauli translates of the code: the map from physical labels to the two symplectic pairings with $g,h$ is surjective by nondegeneracy and independence. Local Pauli covariance therefore allows any choice of joint character.

At a single site, the local Clifford group induces $\mathrm{SL}_2(\mathbb F_3)$ on its Pauli labels. The Fourier and quadratic phase gates supply the elementary symplectic matrices. Set $e=(1,0)$ and $f=(0,1)$. The ordered pair $(g_i,h_i)$ can be taken to be one of:

| Local rank | Ordered pair of local generators |
|---|---|
| 0 | $(0,0)$ |
| 1 | $(e,0),(0,e),(e,e),(e,-e)$ |
| 2 | $(e,f),(e,-f)$ |

For rank one, the ratio of the coefficients of the two proportional columns is a projective point, and a local determinant-one transformation can send any nonzero vector to $e$. For rank two, the determinant of the ordered pair fixes its orbit: two invertible matrices with the same determinant have determinant-one quotient. Permuting the four sites lets us sort their types. The seven types yield $\binom{10}{4}=210$ sorted lists. Removing noncommuting or dependent generator pairs leaves **79** lists. Some lists describe equivalent codes; retaining them only repeats tests. [Bahramgiri and Beigi, *Graph States Under the Action of Local Clifford Group in Non-Binary Case*, §III](https://arxiv.org/abs/quant-ph/0610267)

## Removing small stabilizers

If $S$ contains a weight-one word, the code is confined to a fixed local state at that site. In a suitable local basis the corresponding one-sided compression of $H$ is $I-|0\rangle\langle0|/2$ on Bob and is positive. The remaining three-copy endpoint applies.

If $S$ contains a weight-two word, local Clifford transformations and a shift of labels put its eigenspace on those two sites into the form $\operatorname{span}\{|j,j\rangle:0\le j<3\}$. Indeed a diagonalized check equates two ternary symbols up to an invertible affine relabeling. Restricting Alice to that space makes the two-site compression separable. For clarity, on Bob's unequal strings the compression has only nonnegative product-diagonal entries. On Bob's matched strings $|j,j\rangle$ it is, in the two logical indices,

$$
\frac14|\Omega\rangle\langle\Omega|+\sum_{i\ne j}|i,j\rangle\langle i,j|.
$$

To see separability, take the three coordinates of $v$ independently and uniformly among the cube roots of unity. The average of the unnormalized projector onto $v\otimes\bar v$ is $|\Omega\rangle\langle\Omega|+\sum_{i\ne j}|i,j\rangle\langle i,j|$. A quarter of that average, plus the remaining diagonal terms, gives the displayed block. This is the two-site instance of the even-repetition argument cited above. Tensoring a separable positive block with a two-block-positive operator preserves two-block positivity: contract the original vector by each product bra in a separable decomposition, which cannot increase its Schmidt rank, and sum the resulting nonnegative expectations. The unrestricted two-copy endpoint now applies.

Of the 79 lists, 30 are handled by a weight-one word and 31 more by a weight-two word.

## The logical Bell spectra and the overlap bound

For $b$ sites with a two-check group $S$, the logical dimension is $D=3^{b-2}$. Bob splits into nine local syndrome subspaces, one for each character of $S$. In each sector the compressed operator is diagonal in a basis of $D^2$ maximally entangled states across Alice's logical space and this sector of Bob. The eigenvalues are indexed by Pauli cosets $u+S$ of fixed syndrome and equal

$$
\lambda(u+S)=\frac{1}{9}\sum_{v\in u+S}\left(-\frac12\right)^{b-\operatorname{wt}(v)}.
$$

Here $\operatorname{wt}(v)$ is the number of nonidentity sites. One way to see the coset average is to start from the physical Bell basis. The one-site identity label has eigenvalue $-1/2$, and the eight orthogonal Bell vectors have eigenvalue $1$. Projecting a physical Bell vector onto Alice's chosen character merges the nine vectors in its stabilizer coset, up to phases, with equal squared projections $1/9$. A physical Pauli maps one syndrome eigenspace onto another unitarily, so the resulting normalized logical vector has $D$ equal Schmidt coefficients. Distinct logical Pauli classes in the same sector are orthogonal by the trace orthogonality of logical Paulis. This is the spectrum of Mishra and Senthilkumar, Proposition 14(a). Projecting onto a syndrome on Bob preserves the Schmidt-rank bound, so each sector can be checked separately.

A unit vector of Schmidt rank at most two has squared overlap at most $2/D$ with a normalized $D$-dimensional Bell vector. Indeed its coefficient matrix has Frobenius norm one and nuclear norm at most $\sqrt2$. Its overlap with a Bell vector is the trace pairing against a unitary divided by $\sqrt D$. For $b=4$, write the sector eigenvalues in increasing order as $\lambda_1,\ldots,\lambda_{81}$. Among probability vectors with each entry at most $2/9$, the smallest weighted sum assigns probability $2/9$ to each of the first four and $1/9$ to the fifth. Thus

$$
\langle H^{\otimes4}\rangle\ \ge\ \frac{2(\lambda_1+\lambda_2+\lambda_3+\lambda_4)+\lambda_5}{9}
$$

for each normalized Schmidt-rank-at-most-two vector in that sector.

Of the 18 remaining lists, 16 have four active sites. Their 144 sectors comprise 87 with nonnegative spectrum and 57 with a negative eigenvalue that pass this overlap bound. The other two lists have one idle site. On the three active sites they are equivalent to $\langle XXX,ZZZ\rangle$ up to generator inversion. Proposition 12 cited above proves that its compression is separable. The checker also verifies this from the spectra: multiplied by $9\cdot2^3$, the nine eigenvalues in a sector are either $36$ eight times and $63$ once, or $36$ six times and $54$ three times. For a Bell-diagonal $3\times3$ block with smallest eigenvalue $m\ge0$, the condition $\sum_i(\lambda_i-m)\le3m$ implies separability. To see this, allocate $(\lambda_i-m)/3$ copies of $I+3P_i$ to each Bell projector $P_i$ and leave the unused multiple of $I$. Each $I+3P_i$ is separable by the same product-phase average above, with the missing product-diagonal terms added and a local unitary applied. Both spectra pass. The remaining idle site carries $H$, whose one-copy endpoint holds. This exhausts the 79 lists and proves the theorem.

## Exact replay

Run `python3 checks/four-copy-werner/stabilizer_codes.py` from the repository root. [Verification script](../checks/four-copy-werner/stabilizer_codes.py). It enumerates the local profiles, computes a coset's syndrome by its two symplectic pairings, and evaluates the scaled integer eigenvalue $9\cdot 2^b\,\lambda=\sum_{v\in u+S}(-1)^{b-\operatorname{wt}(v)}2^{\operatorname{wt}(v)}$. It checks the syndrome and logical dimensions, the four profile counts, the 87 and 57 sector counts, and the two three-site spectra. The verifier uses the Python standard library. The overlap argument, separability reductions and the unrestricted lower-copy endpoint are the mathematical inputs to this finite calculation.

## Other approaches checked

- A parity condition on triples of words characterizes when restricting the computational support on Alice’s side makes the entire operator separable. [Coordinate-code argument](four-copy-werner-coordinate-codes.md)
- A sector argument rules out a witness on at most three occupied rows or columns, for any number of copies. Its four-copy specialization is also consistent with the previously known lower-copy reductions. [Sparse support and integer checks](four-copy-werner-sparse.md)
- Tomar’s finite certificate has strictly positive slack at $t=0.4979$, where the endpoint is $t=1/2$. Spectral comparison and the published margin extend the guaranteed interval to $t=0.49791143285$. The reference margins alone leave a gap to $1/2$. [Comparison, assumptions and replay](four-copy-werner-margin.md)

## Four occupied words, with any number of copies

For any number of copies and arbitrary finite local dimensions, a Schmidt-rank-at-most-two vector has nonnegative endpoint expectation whenever Alice occupies at most four words of some local product basis. Bob is unrestricted. Any four-copy qutrit counterexample must therefore occupy at least five of the 81 words on each side in every paired local product basis. A second argument shows it must use at least twelve nonzero coefficients, including four in distinct rows and columns. The unrestricted question permits all these possibilities. [Four-word theorem, prior work and finite checks](werner-followup/four-words.md) · [Support matching argument](werner-followup/support-matching.md)

## Extensions to single checks and arbitrary-plane certificates

A qutrit Pauli check fixes a 27-dimensional eigenspace on Alice. For every check acting on three sites we prove the endpoint on that entire space, with the fourth site and Bob unrestricted. For a check acting on all four sites, both Bob sectors with a different parity are also proved. Within this one-check family only the sector where both parities match can contain a negative rank-two witness. There it would require at least five occupied computational rows and columns. Local positivity holds around all 351 two-word diagonal zeros of the matching sector. [Three-site proof](werner-followup/weight-three.md) · [Four-site proof](werner-followup/weight-four.md) · [Four-row exclusion](werner-followup/four-rows.md) · [Local equality sets and prior results](werner-followup/parity-zero-neighborhoods.md)

For a more general class of supports we certify every complex parameter on a specified projective line of Alice support matrices, with arbitrary Bob and all complex perturbations of its direction of operator norm at most 1/200. A separate theorem gives a four-copy lower bound of 1/3 whenever all codewords have maximally mixed one-site marginals. Dense planes can also be tested directly. [Projective-line proof and checks](werner-followup/projective-line.md) · [Marginal bounds and density by product branches](werner-followup/marginals-and-planes.md) · [Exact plane certificates](werner-followup/plane-certificates.md)

In 304 full-space complex rank-two optimizations, 200 final floating-point energies were negative. Direct partial traces on the exact represented factors gave positive energies in every case. A further 72 barrier-search checkpoints were also positive. The full sign remains open. Two analytic obstructions explain why fixed lower-copy decompositions and one proposed class of channel certificates cannot settle it. [Search records and reproduction](../checks/four-copy-werner/unrestricted-search/README.md) · [Exposed face of the full Schmidt cone](werner-followup/exposed-face.md) · [Limits of the covariant certificate](werner-followup/covariant-certificate.md)


## Restrictions on a potential negative witness

A first parameter at which the unrestricted minimum vanishes would impose explicit lower bounds on all eight single-site marginals and a separation between the two Schmidt support planes. On the slice with six vanishing pair traces, the endpoint is nonnegative when the smaller singular value is at most the larger divided by $\sqrt 5$. The two-plane determinant formulation and its certificate obstructions cover general pairs of planes. [First-zero conditions](werner-followup/first-zero.md) · [Pair-traceless bound](werner-followup/pair-traceless.md) · [Determinant formulation](werner-followup/determinant/README.md) · [Cubic variations at qubit wedge zeros](werner-followup/qubit-wedge-cubic.md)

Several relaxed problems admit exact negative examples. The notes identify which replica, partial-transpose and local-filter conditions those examples satisfy. An actual counterexample would require a physical rank-two matrix. [Finite determinantal extensions](werner-followup/finite-hierarchy.md) · [Bose-symmetric and PPT extensions](../checks/four-copy-werner/bose-ppt/README.md) · [Two-site filtering](werner-followup/two-site-filters.md)
