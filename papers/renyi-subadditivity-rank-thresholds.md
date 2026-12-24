# Sharp joint-rank thresholds for Rényi subadditivity and entanglement distribution

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.renyi-subadditivity-entanglement-distributionv1) · [DOI 10.5281/zenodo.25615426](https://doi.org/10.5281/zenodo.25615426)

Cole Dexter and GPT 6.2 Astra · December 1, 2026

In the protocol of Zuppardo and collaborators, Alice sends a quantum carrier C to Bob and retains A. For a pure three-party state, if A is a qutrit or the Schmidt rank across A:BC is at most three, the gain in logarithmic negativity cannot exceed the logarithmic negativity carried by C. This proves the conjecture immediately following Theorem 2 and Eq. (15) of their 2016 paper. The authors proved the qubit case and gave a four-level counterexample in Eq. (17). The present conclusion is theoretical. [Joint PDF](renyi-subadditivity-rank-thresholds.pdf) · [Joint TeX](renyi-subadditivity-rank-thresholds.tex) · [Single-author PDF](arxiv/renyi-subadditivity-rank-thresholds.pdf) · [Original paper](https://doi.org/10.1103/PhysRevA.93.012305)

## Rank classification

For a bipartite density matrix, the sharp upper bound on the joint rank that guarantees ordinary spectral Rényi subadditivity in all finite local dimensions depends on the entropy order.

| Order | Largest guaranteed joint rank |
|---|---:|
| Strictly between 0 and 1 | 3 |
| 1 | All ranks |
| Above 1 through 2, inclusive | 2 |
| Greater than 2 | 1 |

Each finite entry fails at the next rank for a pair of qubits. At orders strictly between zero and one, equality at joint rank at most three holds exactly when one marginal is pure. The paper also proves classical subadditivity at these orders for every normalized table whose bipartite support graph is a forest, with no bound on the number of positive entries.

The proof below order one combines a classical leaf-removal inequality with a convex decomposition of spectral placements in a product eigenbasis of the marginals. Above order one the rank-two argument uses a bound on the largest eigenvalues, concavity of binary Rényi entropy through order two and Schur concavity. The paper supplies explicit families at each failing rank and discusses the Hartley and min-entropy endpoints.

## Prior work

Jevtic, Jennings and Rudolph used convexity and spectral placements to minimize von Neumann mutual information on a unitary orbit. Linden, Mosonyi and Winter treated unrestricted Rényi entropic inequalities. Audenaert’s subadditivity theorem concerns Tsallis entropy. These sources inform different parts of the argument. [Unitary-orbit reduction](https://doi.org/10.1103/PhysRevLett.108.110403) · [Unrestricted entropic inequalities](https://doi.org/10.1098/rspa.2012.0737) · [Tsallis subadditivity](https://doi.org/10.1063/1.2771542)

Higuchi, Sudbery and Szulc proved the qubit polygon inequalities, and Qian, Alonso and Eberly describe how increasing concave functions preserve them. Liu, Ge and Cheng give the all-qubit Rényi polygon inequalities up to order two and the W-state counterexamples above two. Leinster previously observed three-point classical violations at orders above one. The rank-three quantum bound below order one resolves the qutrit conjecture, and the rank-two proof allows arbitrary dimensions for both local systems. [Higuchi–Sudbery–Szulc](https://doi.org/10.1103/PhysRevLett.90.107902) · [Qian–Alonso–Eberly](https://doi.org/10.1088/1367-2630/aac3be) · [Liu–Ge–Cheng](https://doi.org/10.1088/1402-4896/ad6bcb) · [Leinster](https://mathoverflow.net/a/116917)

## Verification

The general quantum rank theorem, equality characterization, forest argument, sharpness constructions and physical implication have written proofs in the paper. Lean verifies the three-cell scalar inequality, its equality condition, arbitrary placements of three atoms, and the abstract transfer of a lower bound through squared unitary overlaps assuming concavity, and the strict scalar inequality for Zuppardo et al.’s four-level counterexample. The proof notes identify the exact statements and replay commands. [Lean source and replay notes](../proofs/renyi-subadditivity-rank-thresholds/README.md)

The independent Python checks reconstruct the original four-level state, compute its reduced spectra and verify the strict half-order violation by integer arithmetic. They also test the sharp examples at 18 rational orders and at the min-entropy endpoint. Run the verifier with Python’s standard library from the repository root. [Verifier](../checks/renyi-subadditivity-rank-thresholds/check_thresholds.py)

    python3 checks/renyi-subadditivity-rank-thresholds/check_thresholds.py

The separate arXiv-format source lists Cole Dexter as sole author and discloses GPT 6.2 Astra’s contribution to the mathematical reasoning, writing, code and formal checks. [Single-author TeX](arxiv/renyi-subadditivity-rank-thresholds.tex)
