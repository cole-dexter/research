# Checking the triangle-regular spectrum theorems

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

The paper resolves Sheffield and Xi’s unrestricted order-of-magnitude question and exhibits a growing sequence of gaps separated by explicit graph realizations. It also characterizes connected graphs at the centers of sufficiently narrow bands. [Joint PDF](../papers/triangle-regular-spectrum.pdf) · [Joint LaTeX](../papers/triangle-regular-spectrum.tex) · [arXiv-format PDF](../papers/arxiv/triangle-regular-spectrum.pdf) · [arXiv-format LaTeX](../papers/arxiv/triangle-regular-spectrum.tex) · [Results in text](../papers/triangle-regular-spectrum.md)

## Replay

The proof uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Set `LEAN_PROJECT` to a Lake project with that revision of Mathlib and its dependencies built, or to the corresponding built Mathlib checkout. Run the command from this repository. The script creates a fresh directory for the proof modules, compiles them in dependency order with warnings treated as errors, imports the results again, and prints their axioms. [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · [Replay script](../proofs/triangle-regular-spectrum/verify-lean.sh)

```sh
LEAN_PROJECT=/absolute/path/to/mathlib4 sh proofs/triangle-regular-spectrum/verify-lean.sh
```

## Statements

The inputs are actual finite simple graphs. The definition of triangle degree uses edges induced by the open neighborhood. The theorem `trianglesAt_eq_cliques` proves that this is the cardinality of the three-vertex cliques containing the vertex. [Graph definitions](../proofs/triangle-regular-spectrum/TriangleGraph.lean) · [Three-clique correspondence](../proofs/triangle-regular-spectrum/TriangleCliques.lean)

| Statement | Kernel-checked conclusion |
| --- | --- |
| `TriangleRegular.one_sided_graph_bands` | For every realized deficit $\delta$ with $r>0$, some integer $x\ge0$ satisfies $0\le rx-2\delta\le128(1+\lfloor\delta/r\rfloor)^2$. |
| `TriangleRegular.sharp_graph_bands` | When $128(1+\lfloor\delta/r\rfloor)^2<r$, the band index is $x=\lceil2\delta/r\rceil$ and $0\le rx-2\delta\le x(x-1)$. |
| `TriangleRegular.unrestricted_gap` | For every $r\ge4096$, the explicit $D$ in the paper satisfies $r\lfloor\sqrt r\rfloor\le256D$, $D\le\binom r2$, and no graph has parameters $(r,\binom r2-D)$. |
| `TriangleRegular.interlaced_forbidden` and `TriangleRegular.Product.product_realizes` | At every index $4096(k+1)^2\le r$, arithmetic establishes both strict inequalities around the forbidden deficit, graph nonexistence excludes it, and explicit Cartesian products realize both endpoint parameters. |
| `TriangleRegular.center_components_exact` and `TriangleRegular.center_connected_turan` | If $2\delta=rk$ and $r>128(k+1)^2$, the induced graph on each component is isomorphic to a complete multipartite graph with $k+1$ vertices per part. For a connected graph Lean identifies an isomorphism to Mathlib’s Turán graph. |

The proof forms classes of closed neighborhoods using overlap greater than half the row size. It counts missing pairs both within a class and within a vertex neighborhood, then bounds the discrepancy. At a band center the equality case forces the complement of each class to consist of equal-sized cliques. The axiom audit reported `propext`, `Classical.choice` and `Quot.sound` for the graph results. [Class partition](../proofs/triangle-regular-spectrum/TriangleCluster.lean) · [Missing pairs](../proofs/triangle-regular-spectrum/SpectrumBlocks.lean) · [Graph theorem](../proofs/triangle-regular-spectrum/TriangleSpectrum.lean) · [One-sided bound](../proofs/triangle-regular-spectrum/SpectrumCenters.lean) · [Obstructions](../proofs/triangle-regular-spectrum/SpectrumGap.lean) · [Product graphs](../proofs/triangle-regular-spectrum/SpectrumProduct.lean) · [Component recognition](../proofs/triangle-regular-spectrum/SpectrumRecognition.lean)

For every integer $s\ge2$, `TriangleRegular.turan_rook_collision` verifies that the rectangular rook graph and the balanced graph with $s+1$ parts of size $t=2s$ are connected, have identical regularity $r=t^2/2$ and triangle degree, and are nonisomorphic. [Rook graph collision](../proofs/triangle-regular-spectrum/SpectrumTuranRook.lean)

The manuscript’s unequal-factor categorical product example gives two connected graphs of different orders with identical local parameters at $r/t^2\to1/4$. This written count extends the equal-factor example credited to Nedela by Šoltés. [Original example, p. 216](https://doi.org/10.1017/S0017089500008740)

The upper bound on the deficit of the smallest missing parameter uses the published existence theorem of Caro, Lauri, Mifsud, Yuster and Zarb. Sheffield and Xi’s original explicit questions are in §1.1. Lean also checks the parameters of the canonical complete multipartite graphs and recognition in both directions. Lean verifies the degree and triangle count of the two complement families used to attain both sharp-band endpoints in arbitrarily large degrees. [Extremizing bipartite-complement family](../proofs/triangle-regular-spectrum/SpectrumWitness.lean) [Exact bands](../proofs/triangle-regular-spectrum/SpectrumSharpBands.lean) · [Canonical Turán graph parameters](../proofs/triangle-regular-spectrum/SpectrumTuran.lean) [Existence theorem, §5.1](https://doi.org/10.1007/s00373-024-02838-w) · [Original questions](https://arxiv.org/html/2507.14473v1#S1.SS1)

## Interior band values and symmetry

## Interior bands

For degree \(r\), triangle count \(c\), and band index \(k\), put \(\eta=rk-2(\binom r2-c)\). Assume \(k\ge2\) and \(r>128(k+1)^2\). A positive offset at most \(k\) is realized exactly when \(\eta=k\) and at least one of the following holds.

- \(k-1\mid r-1\).
- \(k\) is even and \(k+2\mid r-1\).

The open interval \(k<\eta<2(k-1)\) contains no realizations. For the complete band \(k=3\), the possibilities are as follows for \(r>2048\).

| Offset | Condition for existence |
| --- | --- |
| 0 | \(4\mid r\) |
| 3 | \(2\mid r-1\) |
| 4 | \(6\mid r+4\) |
| 6 | \(2\mid r\) |

Offsets 1, 2 and 5 never occur in this range. The finite graph has arbitrary order in all statements. The Lean predicate quantifies over all finite nonempty sizes, and transport by graph isomorphism verifies the labelled representation.

| Lean declaration | What it proves |
| --- | --- |
| `TriangleRegular.first_offset_iff` | Both directions of the first-offset divisibility criterion, including explicit finite graph witnesses |
| `TriangleRegular.recursive_shell` | The precise two alternatives for a cluster and the complementary triangle deficit in each case |
| `TriangleRegular.second_offset_gap` | Nonexistence throughout the next open interval |
| `TriangleRegular.third_band_iff` | Every case in the table and all three exclusions |
| `TriangleRegular.complement_deficit` | Complement identity for actual regular finite graphs |
| `TriangleRegular.induced_complement_deficit` | Complement identity on an isolated finite block |

The Nair–Vijayakumar identity gives the local deficit in the complement. Hak, Kozerenko, Lohvynov and Yarosh previously proved the low-deficit exclusions and the characterization of regular cocktail-party components used in the proof. The Lean development proves these consequences directly and counts the necessary component sizes. [Nair and Vijayakumar, Corollary 2.5](https://doi.org/10.1016/0012-365X(94)90385-9) · [Hak et al., Corollaries 3.7–3.8 and Theorem 4.1](https://arxiv.org/abs/2602.23517)

The [replay script](../proofs/triangle-regular-spectrum/verify-lean.sh) lists the modules in dependency order. Its final Lean invocation imports the compiled modules and prints the axiom dependencies of the main theorems.

The fifth-band criteria give the divisors 6 and 18 of $r+6$ for ordinary and abelian realizability. For $r+6=6p$, the Lean proof treats all finite groups and checks the affine-group witnesses for primes congruent to one modulo three. It gives arbitrarily large realized degrees for which every Cayley model is impossible. The paper additionally deduces vertex-transitive nonexistence from the classical classifications of cubic edge-transitive graphs of orders $2p$ and $4p$. That last deduction is a written proof using the published classification theorems. [Graph criterion](../proofs/triangle-regular-spectrum/OffsetGraphOrder.lean) · [Group criterion](../proofs/triangle-regular-spectrum/GroupOffsetCriterion.lean) · [Infinite family](../proofs/triangle-regular-spectrum/NoCayleyFamily.lean)

The replay compiles the shared row-certificate, small-order and complement modules from the [small-graph project](../proofs/small-triangle-regular-graphs/). The complement count used in both projects is the identity of Nair and Vijayakumar (1994), Corollary 2.5. [Original source](https://doi.org/10.1016/0012-365X(94)90385-9)
