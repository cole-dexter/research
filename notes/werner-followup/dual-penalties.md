# Positive trace and cut penalties in Tomar’s four-copy qutrit archive

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

The physical coefficients of the existing exact certificate at $u=49/100$ admit a small additional positive lower bound. In the unit Frobenius convention, let $P$ be the normalized projector onto the two-dimensional left support used in the isometric lift, let $d=1-|\operatorname{Tr} C|^2/2$ and let $\bar Q(P)$ be the average of the three grouped two-copy endpoint forms. Let $\nu$ and $e$ be the archived trace multiplier and its uniform residual charge in the author's half-squared-norm convention. The released PSD matrices, without modification, imply

$$q_u(C)\ge2(\nu-e)+1.4\times10^{-6}\,d+3.0\times10^{-6}\,\bar Q(P).$$

For rank one, use any two-plane extending the left range. The archive supplies $e<3.9048\times10^{-9}$. Both extra quantities vanish on the physical product core at $u$. In particular, the sharp lower bound $g(u)=(1-2u)(1-u)^3$ holds whenever $d\ge0.01475$ or $\bar Q(P)\ge0.00688$, since $g(u)-2(\nu-e)<2.064\times10^{-8}$. The remaining values exceed the range where the current distance estimate guarantees the sharp bound. [Tomar’s certificate archive](https://doi.org/10.5281/zenodo.23992387) · [Sharp-curve and anchor comparison](sharp-curve.md) · [Geometric cut bounds](product-core-rigidity.md)

## Physical observables

Let $a,b$ be the author's unit lift vectors, so that in the archive convention $C_{\rm arch}=\operatorname{Tr}_{\rm aux}|a\rangle\langle b|$, $\|C_{\rm arch}\|_F^2=1/2$. The first lift is isometric, so $\rho=\operatorname{Tr}_{\rm aux}|a\rangle\langle a|=P/\sqrt2$ and $\operatorname{Tr}\rho^2=1/2$. The trace deficit is $d=1-|\langle a,b\rangle|^2$. Thus the positive operator $I-F_{ij}$ on the full two-replica space represents $d$ whenever $i,j$ are unlike letters of the word. Average over all unlike pairs. This observable will be denoted by $A_d$.

In a moment with at least two copies of $a$ choose two such slots $i,j$. If $F_{ij,S}$ swaps only the physical subsystems in $S$, then $(I-F_{ij,S})(I-F_{ij,T})$ for $S|T$ a two-by-two cut has expectation $1-\operatorname{Tr}\rho_S^2-\operatorname{Tr}\rho_T^2+\operatorname{Tr}\rho^2=Q_{S|T}(P)$. Average over the like-letter choices and over the three cuts, to obtain the positive operator $A_q$. Both observables preserve the like-letter symmetric subspace and are real and invariant under site permutations. The moments $X$ used by the verifier have trace $L=162^4$, so these scalar penalties have the normalization $\operatorname{Tr}(A X)/L$.

## Testing an extraction

The following tests concern only untransposed moments. Write $H$ for the like-letter slot permutation subgroup, $h=|H|$ and $P_H$ for its symmetrizer. The first three slots are symmetric for the words $aaab,bbba$ and the first two and last two slots separately for $aabb$. For each tensor of local Schur types $\lambda$, let $J$ be the tensor product of the integer module bases in the archive and $G=J^*J$. The irreducible unitary factor has dimension $D=\prod_j\dim_{n_j}\lambda_j$. The dimensions for qutrit shapes $4,31,22,211$ are $15,15,6,3$, and for auxiliary qubit shapes $4,31,22$ they are $5,3,1$. Let $K$ be the order of the stabilizer of the four physical shape labels under site permutations and $O=24/K$. All other site permutations are represented by the orbit of size $O$.

The unreduced PSD multiplier for a stored block is $B=WZW^*$ with the two dyadic normalizations included. For a representative $\lambda$, sum $B$ over its stored blocks and average over the stabilizer, denoting this by $\bar B$. To extract $\kappa A$ it is sufficient that in this representative

$$(J^*P_HJ)\bar B(J^*P_HJ)\succeq \frac{\kappa D O}{L}\,J^*P_H A P_H J.$$

Indeed, the twirl makes any physical moment proportional to the identity on the unitary irrep, leaving its positive multiplicity matrix arbitrary subject to the like-letter support and the site symmetries. Its trace on this representative and all copies of the site orbit carries the factor $DO$. Positivity of the displayed matrix tests that the raw multiplier pays for $\kappa A$ on that whole sector. Conjugation poses no further restriction. Here $P_H$ is a symmetrizer of physical slot permutations and $A$ is the physical observable in the displayed compression. The checker verifies the weight, annihilation by the simple raising operators, and exact Specht dimension for all seven local module bases. These tests identify the complete highest-weight multiplicity spaces in the Schur–Weyl decomposition.

The two matrices in this comparison vanish on the kernel of $J^*P_HJ$. The checker chooses independent columns of $J^*P_HJ$ modulo 1000003 and matches their number against the exact symmetric-group character dimension. Since $J^*P_HJ$ is positive semidefinite, the corresponding principal submatrix is nonsingular. Testing the same principal submatrix suffices for the full matrix inequality. The checker forms it over the integers after clearing denominators, and verifies the alternating positive signs of the characteristic polynomial. These signs certify positive definiteness of the restriction, since it is real symmetric. It also checks that every Schur type with an applicable nontrivial target is present. Identically zero target sectors need no multiplier.

The final comparisons in the archive normalization use three disjoint collections of raw multipliers. The $bbba$ blocks pay for $7\cdot10^{-7}A_d$ in all 94 applicable sectors. The $aaab$ and $aabb$ blocks pay for $10^{-6}A_q$ and $5\cdot10^{-7}A_q$ in all 93 and 91 applicable sectors. Their largest exact tests have order 41, 41 and 61, respectively. The archive verifies positivity of the unused blocks and bounds its residual uniformly. Adding these comparisons and converting its normalization gives the theorem.

## Size limit for this method

For trace extraction, the single representative with three qutrits of local shape $4$, one qutrit of shape $31$, and auxiliary shape $4$, already imposes upper bounds of $8.44923\times10^{-7}$, $8.43914\times10^{-7}$ and $1.34444\times10^{-6}$ on the separate $aaab$, $bbba$ and $aabb$ coefficients. These caps can also be seen by a single vector in the symmetric multiplicity space. On the exceptional qutrit let its amplitude on a word with a single $1$ be $v_j$ according to the position $j$, with all other amplitudes zero. Take $v=(1,1,1,-3)$ for $aaab,bbba$ and $v=(1,1,-1,-1)$ for $aabb$. The other factors are in $|0000\rangle$. The entries sum to zero, giving highest weight $31$ on the exceptional qutrit. A transposition of unlike letters contributes $(v_i-v_j)^2$ to the trace-defect form. The four site placements and the unitary irrep give multiplicity $4\cdot5\cdot15^4$. Evaluating against the archive multiplier gives the stated caps. These upper bounds concern blockwise subtraction tested on arbitrary positive multiplicity matrices with like-letter symmetric support in the three untransposed moment families. Using the partly transposed or coupled Gram matrices, redistributing equality multipliers, or using additional physical constraints could change the answer.

## Replay

Download the original $d=3$, four-copy verification package from the linked Zenodo record. Extract the member `release_k4/certs/cert_k4_d3_t49_100.pkl.xz` from `release_k4.tar.gz`. Its SHA-256 is `5e3d3b1c4434bd00b2b814f4c1be6086af78b48a93f0f202532db1c02554929d`. The checker verifies the hash before decoding the file. [Archive](https://doi.org/10.5281/zenodo.23992387) · [Exact checker](../../checks/four-copy-werner/sharp-curve/raw_penalties.py)

From the repository root, using Python 3.11 or later with NumPy 2 and python-flint, run

```sh
python checks/four-copy-werner/sharp-curve/raw_penalties.py \
    /path/to/release_k4/certs/cert_k4_d3_t49_100.pkl.xz --trace-caps
```

The three mandatory comparisons certify the lower bound. The optional flag checks the other two raw-family trace caps. Tomar’s verification of the underlying residual bound and the positivity of the source multipliers are inputs.
