# Four computational Alice words at the Werner endpoint, for every number of copies

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

For each positive integer n and local dimensions d₁,…,dₙ, write T_d=2I−|Ω_d⟩⟨Ω_d| with Ω_d=∑ₐ|a,a⟩. On the bipartite product of these sites, let C be the coefficient matrix of a vector of Schmidt rank at most two.

**Theorem.** If C has at most four nonzero computational rows on Alice, its expectation of ⨂ⱼT_{dⱼ} is nonnegative, with the full Bob space allowed. The same holds for four columns. The paired local symmetry U⊗Ū at each site gives the statement in any local product basis. Thus a negative witness requires at least five occupied computational rows and five occupied computational columns in each such basis. The theorem concerns coordinate support; an arbitrary four-dimensional Alice subspace need not have this form.

The project’s earlier three-row proof uses Tomar’s sector decomposition and a different way of bounding the cross terms. The four-site ternary parity calculation is a special case of the theorem here. [Three-row proof](../four-copy-werner-sparse.md) · [Four-row parity calculation](four-rows.md)

We use induction on the number of sites. The one-copy endpoint follows from |tr C|²≤2||C||²_F. For two copies use the known unrestricted two-copy endpoint theorem, in arbitrary local dimensions; if presented with identical dimensions, isometric embeddings into the maximum dimension give the mixed case. [Fraser, Huber, Pozsgay and Vona, *On the two-copy distillability of Werner states and a new partial trace inequality*](https://arxiv.org/abs/2607.24309) [Song and Chen, *A partial-trace matrix inequality and Werner-state distillability*](https://arxiv.org/abs/2607.23416) [Bharti, Gajjala and Haug, *Two-copy nondistillability of Werner states*](https://arxiv.org/abs/2607.24479)

Let n≥3 and let S be the occupied rows. Projecting onto a chosen local Alice coordinate subspace leaves the vector unchanged when all its words already use that subspace. Whenever the corresponding compressed factor is separable, decompose it into positive rank-one product terms and contract the selected sites. Each contraction produces a vector of Schmidt rank at most two, on a subset of the coordinate words obtained by deleting those sites from S. In particular it still has at most four Alice rows, and the induction hypothesis applies term by term.

If any site uses at most two Alice symbols, at that site Bob splits into the same coordinate subspace and its orthogonal complement. On a containing two-dimensional subspace, the matching block is T₂, and the complementary block is twice the identity. If the entire dimension is one, the factor is a positive scalar. T₂ is separable: for the six Pauli eigenstate projectors P, direct expansion gives T₂=∑ₚP⊗(I−P̄). Thus this case reduces by one site.

Henceforth each site uses at least three symbols. The standard ordered-mismatch sectors of ⨂ⱼT_{dⱼ} are specified by a subset D of sites where row and column differ, together with the ordered pair of letters on those sites. Each row contributes at most one basis entry in each sector. For rows r,t in a sector its Gram entry is 2^|D|(−1)^dist(r,t). Indeed a mismatch gives the local diagonal entry two, equal matching letters give one, and distinct matching letters give minus one. This identity also appears in T. S. Tomar, *Equality cases and every-copy results for the Werner endpoint inequality*, §4.2 (Hexagon 2611.00466v1).

For D≠∅, a specified letter at any site in D occurs on at most two members of S, since at least three symbols occur among at most four rows. Each such sector therefore has size at most two, with a positive semidefinite sign Gram matrix. The sector D=∅ contains the coefficients dₓ=Cₓₓ, with Gram matrix Kₓᵧ=(−1)^dist(x,y).

First suppose every coordinate (x,y) for x,y∈S, x≠y, belongs to a singleton sector. These distinct matrix entries then have independent energy coefficients of at least two. Let M=C[S,S]. The remaining sectors are positive semidefinite, and consequently
$$
Q(C)\ge d^*Kd+2(\|M\|_F^2-\|d\|_2^2)
\ge 2\|M\|_F^2-(\sum_x|d_x|)^2\ge0.
$$
The middle inequality bounds each offdiagonal term below by minus its absolute value. The last uses ∑|dₓ|≤||M||_*≤√2||M||_F, by trace duality against a diagonal phase matrix and the rank bound.

Otherwise some (x,y) with x≠y in S has a sector containing another row z distinct from x. At every site where x differs from y, this requires z=x; in particular z≠y as a word. At a site where x=y the repeated pair of symbols is xy. At a site where x≠y it is xz. Since at least three symbols occur per site, in either case four words are present and there is exactly one repeated pair. Write w for the fourth word. The words y,z,w have pairwise distinct letters at every site; locally relabel these three letters as 0,1,2, respectively, by paired alphabet permutations. Then x has only letters 0 and 1. As n≥3, there are two sites with the same x letter, and all four words use equal letters on these two sites.

The compression to the corresponding Alice space span{|aa⟩ : a=0,1,2} on the two sites is separable. This also follows from the project's general balanced-coordinate theorem in [coordinate-code theorem](../four-copy-werner-coordinate-codes.md). Directly, identify these three Alice words with a, and similarly identify the three matching Bob words with b. Distinct Alice rows differ at both sites, so a nondiagonal matrix element can connect only |a,a⟩ with |b,b⟩, with coefficient +1. The diagonal coefficient on |a,a⟩ is 1 and on |a,b⟩ for a≠b is 4. Every other Bob word has only positive diagonal entries. On the matching Bob space, the sum of |Ω₃⟩⟨Ω₃| and the diagonal projectors |a,b⟩⟨a,b| for a≠b is separable: average the product projector of (∑ζₐ|a⟩)⊗(∑ζ̄ₐ|a⟩) over independent cubic roots of unity ζₐ. The remaining terms are positive diagonal product projectors. This proves separability on the full Bob space even when the physical local dimensions differ. Contract the two selected sites and apply induction, proving the theorem.

The argument makes no assumption about the amplitudes, phases, number of populated Bob columns or number of copies. The unrestricted rank-two Werner problem remains open from four copies onward.

The repeated-pair branch also falls under the one-sided two-sector theorem of Mishra and Senthilkumar. After the relabeling in the proof, the support belongs to the tensor product of the local spans of 0 and 1 together with the single all-2 word. The sector decomposition and the method of isolating individual matrix entries also appear in Tomar’s work. [Two-sector theorem](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/two-sector-class/README.md) · [Tomar, §§4.2–4.3](https://doi.org/10.5281/zenodo.23992370)

Run the [checker](../../checks/four-copy-werner/four_all_check.py) from the repository root with `python3 checks/four-copy-werner/four_all_check.py`. It tests the separable factors and the combinatorial split at selected finite sizes. The induction proves the all-copy assertion.
