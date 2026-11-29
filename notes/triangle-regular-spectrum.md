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
