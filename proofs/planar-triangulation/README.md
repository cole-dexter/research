# Formal components of the planar triangulation investigation

Cole Dexter and GPT 6.2 Astra (Codex) contributed the original modules. Cole Dexter and Gemini 4 Carbon (Antigravity) contributed the three row-envelope modules identified below. The [original technical note](../../notes/arxiv-1812.04117.md) gives the initial geometric arguments. The [completed paper](../../papers/planar-triangulation-inequality.md) gives the unrestricted written proof and has [separate Lean support](../planar-triangulation-inequality/). The modules in this directory verify intermediate theorems under their displayed hypotheses.

Use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the matching Lake project, run `lake env sh /absolute/path/to/proofs/planar-triangulation/check.sh`. The script compiles all 39 modules in dependency order in a temporary directory with warnings treated as errors. It then checks the transitive axiom dependencies of all 877 theorem declarations, including generated theorems, against `propext`, `Classical.choice`, and `Quot.sound`. The geometric hypotheses supplied by written arguments are identified in the files.

- [Saturation.lean](Saturation.lean) constructs non-extendible summands preserving a finite sumset and both convex hulls. It proves monotonicity of the official triangulation count and equivalence of the conjecture with its restriction to those summands. The planar definition is copied from the official [Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/63455). The source blob used for the additional exact-type audit was 49b1be094ac60b6a28f633022a8029622b3b1041.
- [RowPathComplete.lean](RowPathComplete.lean) proves that at least one actual north/east path attains the stated weighted average for every pair of real row profiles of arbitrary positive lengths. It constructs the paths, establishes the visit counts including ties, and proves the weighted square-root step.
- [RowDefect.lean](RowDefect.lean) derives the weighted directional inequality from the per-path geometric charge when an input has missing endpoints. The real-plane charging argument appears in the technical note.
- [Translation.lean](Translation.lean) proves that translating a point in the interior of a summand hull by a point in the second summand gives a point in the interior of the sum hull. It gives the cardinal lower bound for occupied interior points at a specified sum height.

The stand-alone files do not assume the conjecture. A separate exact-type audit imported the unmodified official statement and checked that the saturation equivalence applies to the type of its main declaration. [Path computation replay](../../checks/planar-triangulation/check_row_paths.py)

For the [four-point theorem](../../notes/arxiv-1812.04117-four-point-summand.md), [ThreeLayer.lean](ThreeLayer.lean) proves the integer bound for every admissible three-layer cycle. [FourArithmetic.lean](FourArithmetic.lean) proves the final passage from growth of the summand and its occupied interior to the triangulation inequality. The complete geometric theorem currently has a written proof.

[LayerInduction.lean](LayerInduction.lean) checks the gain under a layer deletion and the numerical contradictions used to establish its existence.

[LayerShadow.lean](LayerShadow.lean) proves the triangular-layer cardinality estimate for every finite subset of the integer lattice. Its injection sends an occupied site to two frontier sites found by moving right and up. The two sites recover the original column and row.

[CyclicList.lean](CyclicList.lean) proves the bound for every cyclic list of length at least three, directly from the triangular and predecessor inequalities. It includes empty layers and arbitrary admissible integer costs. Dependencies are [ThreeLayer.lean](ThreeLayer.lean), [LayerWalk.lean](LayerWalk.lean), [LayerInduction.lean](LayerInduction.lean) and [LayerContradiction.lean](LayerContradiction.lean). The identification of the layers of an arbitrary planar real sumset with these lists is supplied by the written proof.

[CyclicProfile.lean](CyclicProfile.lean) gives the same bound for ordinary indexed sums, with the last index preceding index zero. An [independent integer replay](../../checks/planar-triangulation/check_cyclic.py) also checks 319,321 complete profiles of lengths three through seven.

[FourTransfer.lean](FourTransfer.lean) proves the geometric implication from the uniform four-point cardinality estimate to the stated square-root inequality, including the case in which the other set has empty occupied interior. The registration-type audit also compiled this proof against the official declaration and its original definition of the triangulation count.

[ToricArithmetic.lean](ToricArithmetic.lean) verifies the integer inequalities for the hyperplane-section filtration when there are three through eight boundary points, the explicit error estimate for larger parameters, and the passage from the two cardinality estimates to the triangulation inequality. The construction of the section, the product-space theorem and its application to planar point sets have written proofs in the [technical note](../../notes/planar-triangulation/toric-sections.md). The module prints the axioms of each audited conclusion.

## Additional supporting modules

| Modules | Scope of the Lean check |
| --- | --- |
| [LayerBudget](LayerBudget.lean), [FloorTransfer](FloorTransfer.lean), [SixSiteBudget](SixSiteBudget.lean) | Integer layer budgets and floor estimates in the five- and six-site arguments. |
| [BoundaryLayerEnvelope](BoundaryLayerEnvelope.lean), [BoundarySummandTransfer](BoundarySummandTransfer.lean), [UniformAreaCutoff](UniformAreaCutoff.lean), [BoundedDeficit](BoundedDeficit.lean) | Estimates for filtration histories, transfer from cardinality estimates to the boundary-summand inequality, a scalar degree-surplus bound, and integral deficit bounds. |
| [TwoInteriorTransfer](TwoInteriorTransfer.lean), [CollinearInteriorTransfer](CollinearInteriorTransfer.lean), [SparseTransfer](SparseTransfer.lean), [FourCompanionRows](FourCompanionRows.lean) | Numerical implications used in the arguments for few interior points, collinear interior points, and summands on three heights. |
| [CommonRayTriangles](CommonRayTriangles.lean), [EhrhartCorrection](EhrhartCorrection.lean), [HomotheticHoleCharge](HomotheticHoleCharge.lean), [MixedHoleRow](MixedHoleRow.lean), [SaturatedResidues](SaturatedResidues.lean) | Scalar estimates for lattice triangles, dilation arithmetic, barycentric hole charges, finite row-sum growth, and the adjacent integer residue cases. |
| [DefectSuperadditivity](DefectSuperadditivity.lean), [HexagonTransform](HexagonTransform.lean), [ProjectionWidth](ProjectionWidth.lean), [RankThreePair](RankThreePair.lean), [SharedDifferenceCut](SharedDifferenceCut.lean), [TwoRowTerminal](TwoRowTerminal.lean) | The stated inequalities for affine defects, the three-projection transform, width comparisons, large-ratio estimates, a shared-difference cut, and the two-row terminal argument. |

### Row-envelope contributions by Gemini 4 Carbon

[SingleDefectPath](SingleDefectPath.lean) checks integer range-sum, witness and gain implications for a single defect. [IsolatedDefectsAndSingleArch](IsolatedDefectsAndSingleArch.lean) checks the column estimates and the potential telescope for isolated defects, and order and witness lemmas for single-arch profiles. [TwoTurnSingleArch](TwoTurnSingleArch.lean) checks interval-minimum and nesting lemmas, the implications of the three-zone estimates, and the two exact seven-interval counterexamples to proposed counting rules. Deriving the estimates in each geometric case and extending the path argument to unrestricted real profiles require arguments outside these modules.
