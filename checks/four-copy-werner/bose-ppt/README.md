# Fully PPT Bose-extension obstructions for the Werner ancilla lift

Let Ω_d=∑ᵢ|i,i⟩, E_d=|Ω_d⟩⟨Ω_d| and T_d=2I−E_d. The lifted four-copy observable is W=E₂⊗T₃⊗⁴ across A:B, with each side of dimension 162. Product expectations on A:B encode Schmidt-rank-at-most-two expectations of T₃⊗⁴ by contracting the two auxiliary qubits with Ω₂. The certificates give exact negative values for relaxations of the product-state cone. Whether any Schmidt-rank-two state has negative expectation at the unrestricted four-copy qutrit endpoint remains open. For the convention H₃=I−E₃/2 with unnormalized E₂, divide all four-copy expected values by 16.

## Four-copy results

| Test on the A:B marginal | Certified expected value for W |
|---|---:|
| PPT on A:B | Exact minimum −60/17 |
| Extension to two Bob slots, supported on their symmetric subspace, PPT across every cut | At most −139177215887/155092586767 |
| Permutation-invariant extension through seven Bob slots, PPT across every cut | At most −5/9289 at seven slots |
| Symmetric-subspace extension without PPT to any finite k Bob slots | At most −1/k |

The 2-Bob number is an explicit attainable value. The negative results for seven Bob slots use ordinary permutation invariance. The two-Bob test imposes the stronger support condition.

## First PPT minimum

Write P_d=E_d/d and Q_d=(I−P_d)/(d²−1), both of trace one. Twirl any PPT state by U⊗Ū independently for all five pairs and permute the four physical sites. The objective, trace, positivity and PPT conditions are preserved. Each state so obtained is described by ten probabilities x_{a,m}, where a is 0 for Q₂ and 1 for P₂ and m counts the P₃ sites among the four other pairs; conditional on m use the uniform average over subsets. The objective coefficient is zero at a=0 and 2(−1)^m2^(4−m) at a=1. After transposing one party the eigenvalues of P_d and Q_d on swap sign s∈{+1,−1} are s/d and (1−s/d)/(d²−1). Thus the ten PPT constraints are indexed by the qubit swap sign and the number of negative qutrit swap signs. In column order (a=0,m=0,…,4) followed by (a=1,m=0,…,4), an optimal primal probability vector is

(24,0,12,0,0, 0,12,2,1,0)/51.

Multiplying each PPT constraint by 6·24⁴, the nonnegative dual multipliers in row order (+,j=0,…,4), (−,j=0,…,4) are (0,0,1/544,13/1088,15/2176,0,0,0,1/3264,0), with trace multiplier −60/17. The exact primal and dual inequalities and equality of objectives are verified in `check_first.py`.

## Second Bose–PPT certificate

For n physical qutrit sites put D=2·3ⁿ. Use a positive extension X on A⊗B₁⊗B₂ with the latter factors restricted to their symmetric subspace. Require X to be PPT across every bipartition. Write Y=X^{Γ_A}. On the qubit and each qutrit separately, list in lexicographic order the six permutations p=0,…,5 of three slots (A,B₁,B₂), and write U_p for their permutation matrices. The JSON data specifies an integer Hermitian matrix Y by summing coefficient times the tensor products of these local matrices. The coefficient of a tuple of permutation indices is indexed by its lexicographically smallest representative under:

* permutation of the n qutrit sites;
* simultaneous left or right multiplication on every site, including the qubit, by the permutation exchanging B₁ and B₂;
* simultaneous inversion on every site.

An absent representative has coefficient zero. The left and right symmetries independently imply S_B Y=Y=Y S_B, hence Bose support for X. The inversion symmetry makes Y real symmetric. It suffices to test Y, Y^{Γ_A} and Y^{Γ_{B₂}} for positivity, because global transposition and exchanging Bob slots give every partial transpose of X.

For each of these three tests, the six local partially transposed permutations span a unital real *-algebra. The code verifies closure under products and transposes on the original d³-dimensional spaces, and exhibits small invariant subspaces on which their combined action is faithful (an exact rank comparison verifies injectivity). Without a transpose the representations are the trivial representation, the two-dimensional standard representation, and, when d=3, the alternating representation. When slot a is transposed, use the two-dimensional span of Ω_{ab}⊗|0⟩_c and Ω_{ac}⊗|0⟩_b, together with one scalar representation at d=2 and two at d=3, furnished by vectors whose transposed-site symbol differs from the others. The exact local bases are in `check_bose.py`. Tensoring the local faithful representations remains faithful. Positivity of the blocks implies positivity in the original space: a negative spectral projection, being polynomial in the self-adjoint element, would remain nonzero in the faithful representation. The Gram matrices of the chosen bases need not be identity; compressing a Hermitian operator as VᵀMV directly tests its quadratic form on each invariant subspace.

For n=4 the 118 recorded orbit coefficients in `bose-ppt4.json` give the value −139177215887/155092586767 after normalization. The code checks all 90 finite positive-semidefiniteness conditions by exact, fraction-free Schur complements and tests integer bounds before any fixed-width tensor contraction. The largest blocks have dimension 32. The computation establishes a feasible state and a negative value; optimality at this second level is not asserted.

For n=2 the smaller certificate in `bose-ppt2.json` gives −296444357/2794877912. Appending two fixed product sites with matching local letters for Alice and both Bob slots preserves the value and every extension constraint, yielding a separate four-copy obstruction. A second implementation reconstructs and tests the full physical 5,832×5,832 extension at n=2. Its PSD tests use integer elimination on 162 distinct connected-component matrices, the largest of order 108. It checks both left and right Bob symmetry and independently recomputes the physical objective.

## Seven-slot exchangeable obstruction

For one active qubit–qutrit pair use the unnormalized state ρ=P₂⊗P₃+6Q₂⊗Q₃. Its partial-transpose eigenvalues are nonnegative for all four swap-sign pairs, and its E₂⊗T₃ expectation is −2. Apply the reciprocal real diagonal qubit filters diag(t,1) on Alice and diag(1/t,1) on Bob, preserving E₂ and keeping ρ PPT. Set t=5. The trace is τ=3+2t²+2/t²=1327/25.

Choose the active Bob slot uniformly among k slots. Use the filtered state on A and that slot; each passive slot has qubit |1⟩ and qutrit |0⟩. On the three extra physical qutrits fix Alice at |000⟩, the active Bob at |111⟩ and all passive Bobs at |000⟩. The average extension is permutation-invariant and PPT on every cut, since each term is a tensor product of one PPT bipartite state and pure local states. The unnormalized active-slot expectation is −16. For a passive slot, Alice's conditional qubit-1 qutrit marginal is (3/2+2/t²)I/3, giving value (5/3)(3/2+2/t²). Consequently the marginal value is [−16+(k−1)(5/3)(3/2+2/t²)]/(kτ), negative through k=7.

## Every finite level without PPT

Keep Alice's auxiliary qubit at |0⟩, and form a uniform coherent superposition over the identity of one active Bob. The active Bob qubit is |0⟩, all others |1⟩. Put a normalized maximally entangled qutrit between Alice and the active Bob on the first site, with all other physical systems in fixed |0⟩ states. The pure extension is supported on the Bob symmetric subspace. Contracting with E₂ on A:B₁ keeps only the branch in which B₁ is active. Its four-copy physical expectation is −1, giving −1/k in the marginal. The assertion does not impose PPT on this extension.

## Reproduction and scope

Run `python3 check_first.py` and `python3 check_bose.py` from this directory; both rely only on the standard library. Run `python3 check_direct_four.py` with NumPy and `python3 check_physical.py` with NumPy and SciPy. The former uses `check_bose.py` and the four-copy JSON, the latter only the two-copy JSON. Certificate generation used floating-point semidefinite programming followed by mixing in the normalized Bose-subspace identity and rationalizing; all claims above are proved by the separate exact computations or analytic constructions.

The extension tests follow the separability hierarchy of Doherty, Parrilo and Spedalieri. Vollbrecht and Werner describe the unitary-twirling method used in the symmetry reduction. Bharti, Gajjala and Haug derive a qubit-ancilla formulation of finite-copy Werner distillability. [Symmetry reduction](https://arxiv.org/abs/quant-ph/0010095) · [Werner endpoint and qubit ancilla](https://arxiv.org/abs/2607.24479)

PPT-assisted activation of undistillable Werner states is established in prior work of Vollbrecht and Wolf, so the existence of a PPT activator is background. Mishra–Senthilkumar also give finite-level extension obstructions for a different tensor-stable positive-map family, with a flagged Bose construction at seventeen copies. These statements concern different tests and observables. No claim of priority is made for the numerical constants above. [Doherty–Parrilo–Spedalieri](https://arxiv.org/abs/quant-ph/0308032) [Vollbrecht–Wolf](https://arxiv.org/abs/quant-ph/0201103) [Mishra–Senthilkumar comparator](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/whole-problem-routes/code/level2_flag_obstruction.py)
