# Checking three minimum triangle-regular graph orders

**Co-authors and owners** — Cole Dexter and GPT 6.2 Astra

Hak, Kozerenko, Lohvynov and Yarosh list four pairs in §5 of their 2026 preprint for which they did not know an example. The pairs specify the ordinary degree and the number of triangles containing each vertex of a finite simple graph. The three cases below have connected witnesses, and the lower bounds cover all finite nonempty simple graphs. For the fourth listed pair, $(9,23)$, the minimum-order proof establishes $n\ge18$. The cited paper also asks whether this pair can be realized. [Original question, §5](https://arxiv.org/html/2602.23517v2#S5) · [Joint paper](../papers/small-triangle-regular-graphs.pdf) · [arXiv-format paper](../papers/arxiv/small-triangle-regular-graphs.pdf) · [LaTeX and release links](../papers/small-triangle-regular-graphs.md)

| Pair | Minimum order | Edges | Triangles | Diameter | Matrix |
| --- | ---: | ---: | ---: | ---: | --- |
| $(8,17)$ | 15 | 60 | 85 | 2 | [JSON](../proofs/small-triangle-regular-graphs/Graph8_17.json) |
| $(9,17)$ | 18 | 81 | 102 | 2 | [JSON](../proofs/small-triangle-regular-graphs/Graph9_17.json) |
| $(10,23)$ | 18 | 90 | 138 | 2 | [JSON](../proofs/small-triangle-regular-graphs/Graph10_23.json) |

## Rebuild the formal proof

The proof uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Set `LEAN_PROJECT` to a built Mathlib checkout at this revision or a Lake project with these dependencies. The command rebuilds the local graph lemmas and certificates in a fresh directory with warnings treated as errors. It then imports the published theorem and prints its axioms. [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · [Build script](../proofs/small-triangle-regular-graphs/verify-lean.sh)

```sh
LEAN_PROJECT=/absolute/path/to/mathlib4 sh proofs/small-triangle-regular-graphs/verify-lean.sh
```

`TriangleRegular.Small.three_minimum_orders` asserts that each order is attained by a connected graph and gives a lower bound for every finite nonempty realization. The vertex triangle degree is the number of edges induced by the open neighborhood. The imported theorem `TriangleRegular.trianglesAt_eq_cliques` proves equality with the number of three-vertex cliques containing the vertex. The audit for the combined theorem reports `propext`, `Classical.choice`, and `Quot.sound`. [Main statement](../proofs/small-triangle-regular-graphs/SmallTriangleMinima.lean) · [Row certificates](../proofs/small-triangle-regular-graphs/RowCertificate.lean) · [Order exclusions](../proofs/small-triangle-regular-graphs/MinimumOrders.lean) · [Clique correspondence](../proofs/triangle-regular-spectrum/TriangleCliques.lean)

## Discovery and independent checks

For $(8,17)$, we enumerated triangle-free cubic graphs on ten vertices with `geng -t -d3 -D3 10`. For each graph we took the line graph, whose vertices are the original 15 edges, and searched for a spanning 2-factor that could be added without creating any triangle. At each step we chose a vertex with few available partners and rejected a proposed edge if its ends already had a common neighbor. A successful base graph has graph6 string <code>I?Bcu&#96;gM?</code>. The augmented line graph is $(6,2)$-triangle-regular. Its complement gives the first listed matrix. [nauty and geng](https://pallini.di.uniroma1.it/)

For the 18-vertex examples we searched in the complements, prescribing degrees 8 and 7 and target triangle degrees 11 and 8. A switch replaced two disjoint edges with two previously absent edges on the same four vertices. Annealing minimized the sum, over vertices, of the squared differences between the current and target triangle degrees. A score of zero supplied a candidate. All three frozen matrices were subsequently checked vertex by vertex.

The independent Python verifier decodes the Lean bit rows, compares them with the JSON matrices, counts incident triangles by enumerating all unordered triples, and computes all distances by breadth-first search. It also checks that the multisets of common-neighbor counts along incident edges distinguish vertices. They yield 2, 11 and 9 distinct signatures in the three graphs, respectively. Run with ordinary Python 3, which enables assertions by default. [Verifier](../proofs/small-triangle-regular-graphs/verify_witnesses.py)

```sh
python3 proofs/small-triangle-regular-graphs/verify_witnesses.py proofs/small-triangle-regular-graphs
```

## Uniqueness of the order-15 graph

Each point of the complement of an order-15 $(8,17)$ graph belongs to two of its ten triangles. Treating the points as edges between their two triangles gives a cubic multigraph on ten vertices. The proof shows that its support is triangle-free, its multiplicities are at most two, and its doubled edges match the degree-two vertices. Once the multigraph is specified, its line graph gives the forced adjacencies. Every completion to a $(6,2)$ graph has to add edges without introducing a new triangle. The reduction and complete enumeration establish one isomorphism class. This part is computational.

A standard-library Python checker builds connected supports by vertex augmentation, adds the possible disconnected unions, and checks the isomorphism type of the unique completion against the JSON matrix. A second checker enumerates supports with nauty 2.8.9 and all degree completions by backtracking. The optional SAT checker uses one Boolean variable for each possible extra edge and clauses enforcing exact vertex degrees and excluding every new triangle. CaDiCaL 2.1.2 found exactly one satisfying assignment across the 38 matching choices on the 167 support classes. The checker finds an isomorphism to the frozen complement by a separate vertex search. The graph generator in some distributions is named `nauty-geng`. [Standard-library census](../proofs/small-triangle-regular-graphs/independent_census.py) · [Backtracking checker](../proofs/small-triangle-regular-graphs/minimum_census.py) · [SAT checker](../proofs/small-triangle-regular-graphs/check_uniqueness_sat.py) · [nauty](https://pallini.di.uniroma1.it/)

```sh
python3 proofs/small-triangle-regular-graphs/independent_census.py proofs/small-triangle-regular-graphs/Graph8_17.json
python3 proofs/small-triangle-regular-graphs/minimum_census.py geng
geng -q -t -d2 -D3 10 > supports.g6
python3 proofs/small-triangle-regular-graphs/check_uniqueness_sat.py supports.g6 --solver cadical
```

## Earlier census witnesses

Gordon Royle and Derek Holt published an archive of vertex-transitive graphs on fewer than 48 vertices in 2020. Extracting graph6 records from the original order-18 deposit gives four realizations of $(9,17)$ and two of $(10,23)$ at the now-proved minimum order. Caro and Mifsud’s [graph database](https://rcgraphs.research.um.edu.mt/rc_graph_database_general.html) also explicitly lists an order-18 $(9,17)$ graph, `NoncayleyTransitive, {18, 3}`. The indices below are one-based within each compressed file. These vertex-transitive witnesses are distinct from the non-vertex-transitive matrices in this release. [Royle–Holt deposit](https://doi.org/10.5281/zenodo.4010122)

| Member of `alltrans18.tar` | Pair | One-based graph6 records |
| --- | --- | --- |
| `alltrans18_k=09.gz` | $(9,17)$ | 35, 36, 44, 47 |
| `alltrans18_k=10.gz` | $(10,23)$ | 31, 41 |

Download `alltrans18.tar` from that deposit and pass its path to the same verifier. It checks the repository-deposited MD5, decodes every graph in the two degree files, and compares the complete sets of matching records with the indices above. These historical record checks run in Python. [Original archive file](https://zenodo.org/api/records/4010122/files/alltrans18.tar/content)

```sh
python3 proofs/small-triangle-regular-graphs/verify_witnesses.py proofs/small-triangle-regular-graphs --archive /absolute/path/to/alltrans18.tar
```
