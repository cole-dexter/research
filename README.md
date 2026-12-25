# Open research

Cole Dexter and collaborators study open problems in mathematics, theoretical computer science, quantum information, mathematical biology, gravitational lensing, celestial mechanics and empirical public-data studies. The [catalog](papers/README.md) lists **55 manuscripts on alphaXiv**, with **55 completed manuscripts** (including scoped public-data and numerical studies). Joint editions credit their contributors, and the multiplane lens preprint and the studies in the preprints directory have sole-author submission editions with explicit AI disclosure.

Zenodo archives [23 of these preprints](papers/README.md#published-papers) with version-specific DOIs. For research correspondence, email [cole@co-dex.io](mailto:cole@co-dex.io).

[Search the portfolio](https://co-dex.io/#papers) · [Browse by subject](research-index.md) · [Read the papers](papers/README.md#published-papers) · [Authors and credit](AUTHORS.md)

## Recent work

- **December 25, 2026.** New [reviewed short manuscripts](preprints/README.md#reviewed-short-manuscripts) compare pulsar glitch catalogues, numerically examine relativistic three-body orbit stability, recalculate NOAA high-tide flood days against a newer baseline, and examine archive selection in retrospective USGS aftershock forecast evaluation. These are scoped AI-assisted preprints, not peer-reviewed publications.

- **December 25, 2026.** Five [public-data studies](preprints/README.md) document NOAA temperature and precipitation discrepancies, GBIF taxonomy changes on fixed records, and a likely discontinuity in FAO cassava statistics. All are AI-assisted preprints with scope and replication limitations stated; none is peer reviewed. Two are archived on Zenodo.

- **December 25, 2026.** The [multiplane gravitational lensing preprint](physics/multiplane-lens-images/README.md) gives exact maxima of 14 and 18 nondegenerate images for two lens configurations and improves a general lower bound. It is an AI-assisted sole-author preprint, not peer reviewed. [alphaXiv](https://www.alphaxiv.org/abs/2612.multiplane-point-mass-lens-image-countsv1) · [DOI (v1)](https://doi.org/10.5281/zenodo.25617348)

- **December 24, 2026.** The [revised Meng paper](papers/meng-cube-free.md) determines the maximum at order 72 and classifies all three extremizers. Dimension six remains open in general. [Exhaustive check](proofs/meng-cube-free/)

- **December 11, 2026.** Four [convex geometry preprints](papers/mixed-subdivisions.md) study regular mixed subdivisions, sharp losses with a triangle, incompatible lifting constraints and higher-dimensional counterexamples. The general four-dimensional inequality remains open.
- **December 11, 2026.** The [planar Brunn–Minkowski paper](papers/planar-triangulation-inequality.md) now identifies the original conjecture and pins the sources for its finite checks. The [tree-encoding paper](papers/ola-tree-encodings.md) clarifies the separate distance-one case in Theorem 4.
- **December 7–10, 2026.** [Five MathOverflow formalizations and three Ramsey reductions](proofs/december-2026.md) were merged upstream. The archive links each statement or subcase to its Lean source and review record.

## Selected results

| Question | Result | Read |
| --- | --- | --- |
| How does a planar triangulation count grow under addition? | The square root of the count is superadditive for finite noncollinear point sets. | [Paper](papers/planar-triangulation-inequality.pdf) · [Proof guide](papers/planar-triangulation-inequality.md) |
| How much can pruning and regrafting change a tree encoding? | The number of changed coordinates is at most twice the tree height minus two. The paper also gives an expectation formula and a bound for optimal leaf ordering. | [Paper](papers/ola-tree-encodings.pdf) · [Three results](papers/ola-tree-encodings.md) |
| When is a pair of qutrits genuinely three-dimensionally entangled? | For Bell-diagonal pairs, the nine Bell probabilities give an exact test. States with the same spectrum can fall on opposite sides. | [Paper](papers/qutrit-bell-schmidt-number.pdf) · [Criterion](papers/qutrit-bell-schmidt-number.md) |
| Can entanglement gain exceed the carrier’s logarithmic negativity? | For a pure three-party state it cannot if the sender keeps a system with at most three levels. The paper also determines sharp rank thresholds for Rényi subadditivity. | [Paper](papers/renyi-subadditivity-rank-thresholds.pdf) · [Proof guide](papers/renyi-subadditivity-rank-thresholds.md) |
| How well can we schedule for the worst listed scenario? | For fixed $m\ge3$ identical machines, the optimal polynomial-time approximation factor is $m$, assuming $\mathrm{P}\ne\mathrm{NP}$. | [Paper](papers/minmax-scenario-completion.pdf) · [Algorithm and hardness](papers/minmax-scenario-completion.md) |

Other starting points include [graph localization](papers/extremal-graph-localization.md), [three-run words](papers/three-run-hamming-levenshtein.md), [fixed edit gaps](papers/fixed-hamming-levenshtein-levels.md), [subtraction games](papers/seeded-subtraction-periods.md), [square arrays](notes/oeis-a146123.md) and [a prime-shift counterexample](papers/oeis-a378980.md).

## Reading and reproducing the work

| If you want to… | Start here |
| --- | --- |
| Find a manuscript or its original question | [Papers and editions](papers/README.md) · [Build a PDF](papers/README.md#verification-and-rebuilds) |
| Read finished studies of public climate, crop and biodiversity data | [Preprints on public data](preprints/README.md) |
| Check the scope of a result | [Research index](research-index.md) · [Technical notes](notes/README.md) · [Publication reviews](notes/open-problem-publication-review.md) |
| Inspect a formal statement or replay a proof | [Lean guide](proofs/README.md) · [Example replay](proofs/renyi-subadditivity-rank-thresholds/README.md) |
| Run an independent calculation | [Checks](checks/README.md) · [Computations](computations/README.md) · [Certificates](certificates/README.md) |
| Trace the research history | [Worklog](WORKLOG.md) · [November proof inventory](ROOT_RESULTS.md) · [Credit audit](notes/left-to-solve-credit.md) |

A Lean file may verify a complete theorem, a lemma or a finite calculation. For example, the planar proof combines written geometry with ten formal scalar lemmas and finite arithmetic checks. Each paper’s companion explains the division of work and the required toolchain.

## Open investigations

How few nonzero coefficients can represent an absolutely maximally entangled state of four six-level systems in a product basis? The [support bound and certificate](notes/ame-six-support.md) give a lower bound of 44, while a known construction uses 60.

The [open questions index](research-index.md#work-in-progress) and [physics studies](physics/README.md) explain what remains unresolved and where earlier work takes priority. The [working files](wip/README.md) and [historical development tools](fleet/README.md) preserve intermediate approaches separately from the manuscripts.
