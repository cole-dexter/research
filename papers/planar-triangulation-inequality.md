# The planar Brunn–Minkowski inequality for triangulation counts

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.planar-brunn-minkowski-triangulation-countsv1) · [DOI 10.5281/zenodo.25615516](https://doi.org/10.5281/zenodo.25615516)

Cole Dexter and GPT 6.2 Astra. First released December 3, 2026. Revised December 11, 2026. [Joint PDF](planar-triangulation-inequality.pdf) · [Standalone LaTeX](planar-triangulation-inequality.tex) · [Sole-author arXiv-format PDF](arxiv/planar-triangulation-inequality.pdf) · [Standalone arXiv-format LaTeX](arxiv/planar-triangulation-inequality.tex)

## The question and result

Take any two finite noncollinear sets of points in the real plane. Form their sumset by adding each point of the first set to every point of the second. For a set $P$, let $\tau(P)$ be the number of triangles in a triangulation of its convex hull using every point. The proof establishes
$$
\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}.
$$

Matolcsi and Ruzsa posed this inequality. Böröczky and Hoffman recorded it as equation (3) in a November 2013 preprint. It is Conjecture 1 of Böröczky, Matolcsi, Ruzsa, Santos and Serra. Conjecture 5 in the latter paper asks for the existence of a particular mixed subdivision and remains a separate question. [2013 preprint](https://arxiv.org/abs/1311.0531) · [Conjectures 1 and 5](https://arxiv.org/abs/1812.04117)

Removing occupied boundary layers from each set gives a lower bound on the change in the mixed triangle count. Integrating that bound along layers with matching remaining mass reduces the proof to a comparison at the first terminal layer. A row argument handles supports on two lines and the doubled triangle. In the remaining cases, two successive hyperplane sections bound how much adding a boundary support increases the cardinality of a finite set. These estimates give the terminal comparison using analytic bounds and two finite integer recurrences.

## Reproduce the checks

From the repository root, Python 3 with its standard library can replay the finite arithmetic. Run each command separately.

```sh
python3 -I checks/planar-triangulation-inequality/hollow_frontier.py
python3 -I checks/planar-triangulation-inequality/small_hollow_interpolation.py
python3 -I checks/planar-triangulation-inequality/independent_check.py
```

The first implementation for large boundary supports verifies 141,156 remaining parameter triples. The small-support implementation checks each of six sizes, including 23,060 comparisons where the two diagonal terms of a quadratic are needed. The independent implementation minimizes the budget at fixed mass and checks the quadratic in the ordinary power basis. These computations establish finite propositions inside the general written proof. [Programs](../checks/planar-triangulation-inequality/)

Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` checks ten scalar lemmas, including the thin-row capacity, copositivity, differential inequality and final square-root transfer. From a Mathlib checkout at this pin, use the absolute paths to the two downloaded files. The printed axiom dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The geometry, integration and curve arguments are written proofs. [Lean sources](../proofs/planar-triangulation-inequality/)

```sh
lake env lean /absolute/path/to/ThinTerminal.lean
lake env lean /absolute/path/to/TerminalComparison.lean
```

To rebuild either edition, change into the directory containing its standalone TeX file and run the following command twice.

```sh
pdflatex -halt-on-error -interaction=nonstopmode planar-triangulation-inequality.tex
```

## Priority and review

The 2013 and 2018 preprints prove restricted cases. The arithmetic-mean inequality for two boundary supports with at least four sites each follows from equation (21) of the 2018 preprint. Serra’s 2021 conference abstract reports progress. A December 3 search of public preprints, citation indexes, author publication lists and GitHub found no earlier unrestricted proof. This describes the public records located on that date. Separate Codex reviewers audited the written argument and independently reproduced the finite checks. This repository release has not undergone external peer review. [2015 paper](https://doi.org/10.2140/involve.2015.8.75) · [2020 paper](https://doi.org/10.1007/s00454-019-00131-9) · [Serra’s abstract, p. 30](https://www.theoryofnumbers.com/cant/CANT2021-abstracts.pdf#page=30)

Cole Dexter directed the project. GPT 6.2 Astra and Codex agents developed and reviewed the mathematical argument, designed the checks, formalized the indicated scalar statements, and prepared the manuscript. Gemini 4 Carbon contributed background work on the broader planar problem.

The December 5 circulation review of the earlier 15-page edition records the priority search, the independent checks of the written argument and direct geometric tests on 210,681 pairs. The supporting archive includes technical notes, finite certificates and the associated Lean lemmas. [Circulation review](../notes/planar-triangulation/circulation-review.md) · [Supporting mathematics](../notes/planar-triangulation/README.md)

## December 11 revision

Both editions now have 12 pages. The revision distinguishes Conjectures 1 and 5, credits the planar boundary estimate in Böröczky and Hoffman’s Lemma 3, corrects the uniform-position citation to Chapter III §1 of *Geometry of Algebraic Curves* and clarifies the role of the curve argument. It links to a [fixed version of the verification instructions](https://github.com/cole-dexter/research/blob/ce582a555e4427106c742e4d40f1e2f44bfeba76/papers/planar-triangulation-inequality.md). The theorem and the finite comparisons are unchanged.

The independent arithmetic, geometric checks and ten scalar Lean statements were replayed for this revision. The three supplementary tests can be run from the repository root with Python 3 and a C++17 compiler.

~~~sh
python3 -I checks/planar-triangulation-inequality/dec05_geometry.py
python3 -I checks/planar-triangulation-inequality/dec05_row_paths.py
g++ -std=c++17 -O2 checks/planar-triangulation-inequality/dec05_frontiers.cc -o /tmp/dec05_frontiers
/tmp/dec05_frontiers
~~~

The geometry programs cover 210,681 pairs and 34,030 row-path cases. The expanded arithmetic run tests 300,330,090 small cases and 354,903 large cases. These additional runs are consistency checks. The ranges needed for the proof are specified in the manuscript.
