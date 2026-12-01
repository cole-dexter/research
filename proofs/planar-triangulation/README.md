# Formal components of the planar triangulation investigation

Cole Dexter and GPT 6.2 Astra (Codex). The [technical note](../../notes/arxiv-1812.04117.md) gives the geometric argument and links the source problem. The code uses Lean 4.33.1 and Mathlib from the formal-conjectures checkout pinned by the official checker.

Run ./check.sh with Lean and Mathlib on the environment paths. From a matching Lake project, use lake env followed by the absolute path to this check script. Each module compiles into a temporary directory. The audited declarations use only propext, Classical.choice and Quot.sound.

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
