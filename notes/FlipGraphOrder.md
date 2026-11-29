# Verification of the minimum-order bounds for two-colour flip graphs

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

For every admissible pair of blue and red degrees, the proofs bound the minimum order above and below within a universal factor of 48. They determine exactly which parameter families admit linear order in the sum of the degrees. At maximum red degree they determine the exact minimum and characterize every minimizing graph. The smallest admissible pair has exact minimum $h(3,4)=14$, attained by a dihedral Cayley graph. [Research PR #12](https://github.com/cole-dexter/research/pull/12) · [Paper](../papers/two-colour-flip-graph-order.md) · [Joint edition PDF](../papers/two-colour-flip-graph-order.pdf) · [arXiv-format PDF](../papers/arxiv/two-colour-flip-graph-order.pdf)

## Replaying the Lean development

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a Lake project with that revision of Mathlib built, supply the absolute path to this checkout and run the following command.

```sh
proof_dir=/absolute/path/to/research/proofs/flip-graph-order
lake env bash "$proof_dir/verify.sh"
```

The script checks the modules in dependency order, treats warnings as errors and writes each compiled environment to a fresh temporary directory. The final modules print the axiom dependencies. The printed declarations use only `propext`, `Classical.choice` and `Quot.sound`. [Main theorem](../proofs/FlipGraphOrder.lean) · [Uniform growth criterion](../proofs/flip-graph-order/FlipGrowth.lean) · [Verification script](../proofs/flip-graph-order/verify.sh)

| Mathematical statement | Lean declaration |
|---|---|
| Equivalence to the original strict comparison of undirected local edge counts | `more_blue_iff` |
| Defect identity and forbidden configurations at the boundary | `degree_slack_identity`, `rigid_of_endpoint` |
| General lower bound for every nonempty flip graph | `uniform_order_lower` |
| General upper construction | `exists_twoSide_flip`, `large_slack_parameters` |
| Bounds on the minimum and on actual finite realizations | `minimum_order_bounds`, `realization_order_bounds` |
| Uniform linear-order domain along arbitrary admissible sequences with blue degree tending to infinity | `linear_order_iff_quadratic_slack` |
| Integer-moment bound omitting the centre, and the least order for blue degree three and red degree four | `center_omitted_moment`, `least_three_four`, `minimum_order_three_four` |
| Dihedral graph realizing order fourteen | `SmallOrder.fourteen_is_flip` |
| Minimum at the largest red degree | `minimum_order_at_maximum` |
| Blue component shape and all minimum-order matchings | `blue_component_classification`, `equality_characterization`, `matching_system_isFlip` |

Here `realizationOrders` quantifies over nonempty finite vertex types. A graph uses two disjoint symmetric irreflexive edge relations. The verification counts ordered incidences and proves that each undirected edge contributes twice in any induced subgraph. The uniform constant-factor theorem clears denominators over the natural numbers. The ordinary ratio limits in the paper follow from those inequalities and the cyclic construction.

The source question asks for the minimum order or a nontrivial lower bound. The follow-up asks for the range admitting order proportional to the sum of the degrees. This paper establishes the uniform order of magnitude on the full range and the exact minimum on its upper boundary and at $(3,4)$. The exact value for general interior degree pairs remains open. [Caro et al.](https://doi.org/10.1007/s00373-024-02838-w) · [Mifsud](https://arxiv.org/abs/2401.02315)
