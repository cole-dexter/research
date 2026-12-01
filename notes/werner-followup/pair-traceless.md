# A singular-value bound on the four-copy pair-traceless slice

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let C be an operator on four qutrits with rank at most two and Tr_{ij} C=0 for every pair of sites. If its singular values are s≥t≥0, then

  Σ_i ‖Tr_i C‖² ≤ ( √(s² + t²/3) + 2t/√3 )².

In particular the four-copy Werner endpoint form on this slice, ‖C‖²−(1/2)Σ_i ‖Tr_i C‖², is nonnegative whenever t≤s/√5. All norms in the statement are Hilbert–Schmidt. This leaves comparable singular values untreated. Mishra–Senthilkumar identify this exact slice and its unrestricted FO1 conjecture in [Four-replica notes, §5](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/four-replica-notes/NOTES.md#L402-L429). Their source has no proof of the general four-copy slice.

**Proof.** Scale s to 1, write r=t/s, and choose a singular-value decomposition C/s=P+rR with normalized rank-one matrices P=|u⟩⟨v| and R=|x⟩⟨y|. Define a_j (respectively b_j) as the average over j-site subsets S of ‖Tr_S P‖² (respectively ‖Tr_S R‖²). Thus a₀=b₀=1. The six vanishing partial traces, followed by any additional traces, imply

  a_j=r²b_j,   j=2,3,4.

For any normalized rank-one matrix |u⟩⟨v|, ‖Tr_S |u⟩⟨v|‖² = ⟨u⊗v | F_S |u⊗v⟩, where F_S is the product of physical swaps at sites in S between the two replicas. The four local swaps commute. Positivity of ∏_i(I−F_i) gives

  4a₁ ≤ 1+6a₂−4a₃+a₄,   and   4b₁ ≤ 1+6b₂−4b₃+b₄.

Positivity of (I+F_i)∏_{j≠i}(I−F_j), averaged over i, gives 2b₁≤1+2b₃−b₄. No positivity assumption on the four-copy Werner operator has been invoked.

On vectorized matrices let B_i be the normalized qutrit Bell projector at physical site i and let E=Σ_i B_i∏_{j≠i}(I−B_j) be the orthogonal projector onto exactly one Bell outcome. Put A=3‖E vec P‖² and B=3‖E vec R‖². Inclusion–exclusion and the identity ‖(∏_{i∈S}B_i) vec P‖²=3^{−|S|}‖Tr_S P‖² yield

  A=4a₁−4a₂+4a₃/3−4a₄/27,   B=4b₁−4b₂+4b₃/3−4b₄/27.

On the pair-traceless slice all components with at least two Bell outcomes vanish. Hence, by the triangle inequality and scalar Young inequality, for τ>0,

  s^{−2} Σ_i ‖Tr_i C‖² = 3‖E vec(P+rR)‖²
   ≤ (√A+r√B)² ≤ L A+M B,  L=1+τ,  M=r²(1+1/τ).

Set Z=2b₂−8b₃/3+23b₄/27 and Z'=−4b₂+16b₃/3−58b₄/27. The all-antisymmetric inequalities give A≤1+r²Z and B≤1+Z; the three-antisymmetric inequality gives B≤2+Z'. Choose α=(2−τ)/3, for 0<τ≤2. Using the convex combination B≤α(1+Z)+(1−α)(2+Z') and Lr²=τ M gives

  L A+M B ≤ L+M(4+τ)/3 − (4/27)M(1+τ)b₄ ≤ L+M(4+τ)/3.

Indeed the coefficients of b₂ and b₃ cancel. Minimize in τ: τ=2r/√(3+r²)≤1. The resulting expression is (√(1+r²/3)+2r/√3)². For r=0, pair orthogonality sets a₂=a₃=a₄=0 and the all-antisymmetric inequality directly gives 4a₁≤1. Finally the bound is at most 2(1+r²) precisely when 4r√(3+r²)≤3+r², or r≤1/√5. This proves the singular-value bound.

**Independent sufficient structure, any number of sites.** If C=UV† with U†U=I₂ and some nonscalar Hermitian D satisfies Tr_{ij}(UDV†)=0 for every i<j in addition to the original constraints, diagonalize D. The operators U P_a V† for its two rank-one spectral projections P_a are Hilbert–Schmidt orthogonal, sum to C, and both have all pair partial traces zero by linearity. In rank one, the all-antisymmetric swap product yields Σ_i‖Tr_i C_a‖²≤‖C_a‖²; applying the squared triangle inequality with factor two and Hilbert–Schmidt orthogonality proves the desired bound for C, regardless of singular values.

## Entrywise nonnegative rank-two matrices

Suppose that in some local product basis the entries of $C$ are real and nonnegative. A nonnegative matrix of ordinary rank two is a sum $C=C_1+C_2$ of two entrywise nonnegative rank-one matrices. Indeed the nonnegative span of its columns is a finitely generated pointed cone in a real plane. Its two extreme rays give the two nonnegative column vectors and the coefficients of the other columns form the two nonnegative row vectors. The rank-one case follows directly.

If every pair trace of $C$ is zero, the same holds separately for $C_1$ and $C_2$, since each partial trace is a sum of nonnegative entries. For either summand, every higher trace vanishes too. In the expectation of the product of the local antisymmetric factors $I-F_i$ on its two normalized vector factors, only the constant and single-swap terms then survive. This gives $\sum_i\|\operatorname{Tr}_i C_j\|_F^2\le\|C_j\|_F^2$. Apply the squared triangle inequality in the direct sum of the one-site trace spaces. The two summands have nonnegative Hilbert–Schmidt inner product, so
$$
\sum_i\|\operatorname{Tr}_i C\|_F^2
\le2(\|C_1\|_F^2+\|C_2\|_F^2)\le2\|C\|_F^2.
$$
This argument holds for any number of sites and arbitrary finite local dimensions. It covers every ratio of the two singular values under the stated sign condition.

## The four-site ternary parity check

Put $H_s=\{x\in\mathbb F_3^4:\sum_i x_i=s\}$ and $H=H_0$. Suppose every two-site partial trace of $C$ vanishes. If both its rows and its columns are supported on $H$, then
$$
\sum_i\|\operatorname{Tr}_i C\|_F^2\le 2\|C\|_F^2
$$
at every rank. If its rows are supported on $H$ and its rank is at most two, the same conclusion holds with arbitrary columns.

First take rows and columns in $H$. For $d(x)=C_{xx}$, the diagonal of the partial trace over a pair $S$ gives the marginal $\sum_{x:x_{S^c}=a}d(x)=0$ for each $a$. With $\omega=e^{2\pi i/3}$ our Fourier convention is $\widehat d([w])=\sum_{x\in H}d(x)\omega^{-w\cdot x}$, where $[w]\in\mathbb F_3^4/\langle(1,1,1,1)\rangle$. Some entry occurs at least twice in $w$. Subtracting that constant gives a representative supported on at most two sites. Its Fourier coefficient is a linear combination of the zero marginals, so Fourier inversion gives $C_{xx}=0$ for every $x$.

Deleting any one coordinate is injective on $H$. Each entry of $\operatorname{Tr}_i C$ thus receives at most one summand. Consequently
$$
\sum_i\|\operatorname{Tr}_i C\|_F^2
=\sum_{x,y}\#\{i:x_i=y_i\}\,|C_{xy}|^2.
$$
Distinct words of $H$ match in at most two positions, proving the bound. The same counting gives a stronger conclusion for any Alice row code of minimum distance at least three, with arbitrary columns and rank. Deleting two sites is then injective on the rows, so the zero pair traces force every entry with two or more matching sites to vanish individually. The sum above is at most $\|C\|_F^2$.

For arbitrary columns write $C=\sum_{s=0}^2 C_s$, retaining columns of $H_s$ in $C_s$. In a partial trace over any $S$, each contributing row $x$ and column $y$ agree on $S$. Their remaining indices therefore satisfy $\sum_{j\notin S}(y_j-x_j)=s$. Thus the three partial traces have disjoint entry supports, every $C_s$ inherits the vanishing pair traces, and both sides of the desired inequality add over $s$. The preceding argument treats $s=0$. For each $s=1,2$ the four-copy endpoint is nonnegative for all such $C_s$ of rank at most two. On the pair-traceless slice its value is precisely $\|C_s\|_F^2-\frac12\sum_i\|\operatorname{Tr}_i C_s\|_F^2$, which completes the proof. [Unequal-syndrome theorem](weight-four.md)

## An equal-singular-value example with only one admissible matrix direction

The extra Hermitian matrix $D$ in the sufficient condition above need not exist, even for a partial isometry whose square is zero. Use the ternary words $h(i,j)=(i,j,i+j,i+2j)$ and the orthonormal vectors $\psi_{pq}=\frac13\sum_{i,j\in\mathbb F_3}\omega^{pi+qj}|h(i,j)\rangle$. Every two coordinates determine $(i,j)$, so each vector is maximally entangled across every two-versus-two partition. [Background on these orthogonal-array constructions](https://arxiv.org/abs/1506.08857)

Set $U=(\psi_{00},\psi_{01})$ and $V=(\psi_{10},-\psi_{11})$. Their column spaces are orthogonal, so $C=UV^\dagger$ has two unit singular values and $C^2=0$. For any complex two-by-two matrix $D$, the diagonal at $h(i,j)$ is
$$
(UDV^\dagger)_{h(i,j),h(i,j)}
=\frac{\omega^{-i}}9\big(D_{00}-D_{11}+D_{10}\omega^j-D_{01}\omega^{-j}\big).
$$
On tracing any pair of sites, every off-diagonal term vanishes and the nine displayed diagonal entries are merely relabeled. The three functions $1,\omega^j,\omega^{-j}$ are linearly independent. Thus for each individual pair $S$, $\operatorname{Tr}_S(UDV^\dagger)=0$ holds exactly for scalar $D$. In particular $C$ has zero partial traces over all six pairs, while its admissible matrix directions form a one-dimensional complex space. All distinct codewords differ at exactly three sites and $C_{xx}=0$, so $\sum_i\|\operatorname{Tr}_iC\|_F^2=\|C\|_F^2=2$ in this example.

For two equal singular values, a separate result bounds the objective in terms of the measurable marginal purities in a purification. [Pair-marginal criterion and its exact checks](pair-marginals.md)

## Source scope and reproduction

The source defines FO1 on all rank-two matrices and identifies its implication for the pair-traceless slice. The displayed singular-value bound uses the six exact vanishing constraints and leaves the region $s/\sqrt5<t\le s$ undecided. The distinct first-order sum bound listed in the authors’ [first-order notes](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/first-order-bound/README.md) has a larger constant and holds without those constraints.

The standard-library calculation checks the two commuting-swap coefficient tables, the inclusion–exclusion factors and the exact affine cancellations. The argument above establishes the operator statement. From the repository root run

```sh
python3 checks/four-copy-werner/first-loss/check_pair_traceless_wedge.py
```
