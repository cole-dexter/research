# Extremal vertex and edge metric dimensions of leafless graphs

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.vertex-edge-metric-dimensions-leafless-graphsv1) · [DOI 10.5281/zenodo.25615487](https://doi.org/10.5281/zenodo.25615487)

Cole Dexter and GPT 6.2 Astra. December 1, 2026.

[Joint preprint (PDF)](extremal-graph-localization.pdf) · [LaTeX source](extremal-graph-localization.tex) · [Sole-author edition with AI disclosure (PDF)](arxiv/extremal-graph-localization.pdf) · [Sole-author LaTeX](arxiv/extremal-graph-localization.tex)

In a graph with cyclomatic number $c$, removing $c$ edges can turn the graph into a tree. A set of vertices resolves the graph's vertices, or its edges, when their distance vectors to those landmarks are all different. We prove that every $2$-connected graph with $c\ge3$ needs at most $2c-2$ landmarks for either task. The graph $K_{2,4}$ attains both bounds when $c=3$.

Together with the published results for cactus and theta graphs and the authors' block reduction, this proves Conjectures 5 and 6 of Knor, Sedlar and Škrekovski. The extremal leafless graphs with vertex metric dimension $2c-1$ are the daisies with all cycles even, $\Theta_{p,p,p}$ and $\Theta_{p,p,p+2}$ for $p\ge2$. For edge metric dimension they are all daisies, $\Theta_{1,2,2}$ and $\Theta_{p,p,q}$ with $2\le p\le3$ and $p\le q\le p+2$. [Original conjectures](https://doi.org/10.3390/math10142411)

The proof extends a resolving set across an added path. When the path is at least as long as the old distance between its endpoints, a resolving set that already contains one endpoint needs only one additional landmark at a midpoint. This argument uses the earlier work of Chen and Ma on mixed metric dimension. [Mixed-dimension bound](https://arxiv.org/abs/2607.27573v2) · [Mixed equality characterization](https://arxiv.org/abs/2608.17944)

The written argument gives the graph theorem. Lean verifies the integer distance profiles on the added path, including the exceptional profiles at its boundary. [Lean source](../proofs/extremal-graph-localization/Midpoint.lean)

The independent verifier computes both dimensions exactly on all 583 connected graphs of minimum degree at least two in the graph atlas through seven vertices. It also tests the prescribed-landmark ear and two-petal constructions. [Verifier, scope and replay instructions](../checks/extremal-graph-localization/graph_atlas_check.md)

Run `lean proofs/extremal-graph-localization/Midpoint.lean` using Lean 4.33.1. Each TeX file builds independently with two runs of `pdflatex`.
