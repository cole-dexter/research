# Open research

Independent research in mathematics, theoretical computer science, and quantum information. Cole Dexter leads the program. The joint manuscripts credit the researchers and AI models who contributed to each result. [Authors and ownership](AUTHORS.md)

[Manuscript catalog](papers/README.md#published-papers) · [Research results and proofs](research-index.md) · [Open investigations](research-index.md#work-in-progress)

## Selected results

| Area | Result | Read |
| --- | --- | --- |
| Mathematical phylogenetics | We settled three March 2026 open problems on Ordered Leaf Attachment (OLA) tree encodings posed by Richman, Zhang, and Matsen IV and by Linz, St. John, Semple, and Wicke: every single rooted SPR move changes at most $\min(n-2, 2\,\mathrm{ht}(T)-2)$ coordinates (resolving Conjecture 5), expected negative entries satisfy $\mu^-(T)=\sum_u(1-\frac{2a_u b_u}{s_u(s_u-1)})$ with Yule–Harding mean $(n-2)/3$ and strict caterpillar/complete-binary extrema, and optimal-permutation OLA distance satisfies $d_{\mathrm{OLA}}^*(T,T')\le 2k+2\lfloor k/2\rfloor-3\lt 3k$ for $k=d_{\mathrm{rSPR}}(T,T')\ge2$ (lowering $c=28$ to $c=3$ in Open Problem 2). | [Paper](papers/ola-tree-encodings.pdf) · [Proofs and verification](papers/ola-tree-encodings.md) |
| Quantum entanglement | The nine Bell probabilities give an exact test for genuine three-dimensional entanglement in a Bell-diagonal qutrit pair. Two states with the same 60%, 20%, 20% spectrum can fall on opposite sides of the boundary. | [Paper](papers/qutrit-bell-schmidt-number.pdf) · [Criterion and examples](papers/qutrit-bell-schmidt-number.md) |
| Quantum information | We settled the qutrit conjecture of Zuppardo and coauthors. For a pure three-party state, if the sender keeps a system with at most three levels, the gain in logarithmic negativity cannot exceed the logarithmic negativity across the carrier cut. The original authors gave a four-level counterexample. Our paper also determines the sharp joint-rank thresholds for Rényi subadditivity. | [Paper](papers/renyi-subadditivity-rank-thresholds.pdf) · [Proof and verification](papers/renyi-subadditivity-rank-thresholds.md) |
| Robust scheduling | For every fixed $m\ge3$, the best polynomial-time approximation factor on $m$ identical machines is $m$, assuming $\mathrm{P}\ne\mathrm{NP}$. This answers the question of Bosman and coauthors about worst-case total completion time with an unrestricted number of listed scenarios. | [Paper](papers/minmax-scenario-completion.pdf) · [Hardness proof and matching algorithm](papers/minmax-scenario-completion.md) |
| Graph theory | We classified the leafless graphs that attain the extremal vertex or edge metric dimension, settling two conjectures of Knor, Sedlar and Škrekovski about the number of distance landmarks needed to distinguish vertices or edges. | [Paper](papers/extremal-graph-localization.pdf) · [Proof and graph checks](papers/extremal-graph-localization.md) |
| Combinatorics on words | We characterized the maximum Hamming–Levenshtein gap of three-run words and gave a formula counting words of every length at each fixed positive gap. | [Three-run theorem](papers/three-run-hamming-levenshtein.md) · [Fixed-gap enumeration](papers/fixed-hamming-levenshtein-levels.md) |
| Combinatorial games | We determined the exact period and its asymptotic growth for the seeded three-move family of Miklós and Post. | [Paper](papers/seeded-subtraction-periods.pdf) · [Recurrence and verification](papers/seeded-subtraction-periods.md) |
| Combinatorics | We proved Colin Barker's 2018 generating-function and recurrence conjecture for OEIS A146123 (n × n arrays of squares with every (n-3) × (n-3) subblock summing to 4 and every entry equal to a neighbor), with a self-contained kernel-verified Lean 4 proof. | [Paper](papers/oeis-a146123-square-four-arrays.pdf) · [Lean proof](proofs/OEISA146123.lean) · [Note](notes/oeis-a146123.md) |
| Number theory | An explicit counterexample disproves Karttunen’s prime-shift coprimality conjecture for OEIS A378980. Lean checks the counterexample against the conjectured statement. | [Paper](papers/oeis-a378980.pdf) · [Lean proof](proofs/oeis-a378980.lean) |

The catalog also covers permutation inequalities, graph constructions, tilings, scheduling designs, and integer sequences. Each entry links to the joint edition and the edition prepared for submission. [All manuscripts](papers/README.md)

## Open investigations

- **Entanglement distillation.** Can four copies of the three-level Werner state at its one-copy distillation threshold yield a distillable qubit pair? The exact optimum is known through $t=0.487$, including part of the entangled range. The endpoint $t=1/2$ remains open. Lu’s all-copy qutrit theorem concerns a weaker Werner state. [Primary-source comparison](notes/werner-followup/priority-review.md) A negative test would have to stay a positive distance from every plane with local qubit support at two sites. Any counterexample in the dual formulation must have rank at least six and break collective Weyl symmetry on both sides. [Exact minimum](notes/werner-followup/sharp-curve.md) · [Neighborhood theorem](notes/werner-followup/two-qubit-sites.md) · [Dual rank](notes/werner-followup/dual-low-rank.md) · [Physical charge-support theorem](notes/werner-followup/charge-support.md)

- **Quantum entanglement.** What is the smallest number of nonzero coefficients needed to describe an absolutely maximally entangled state of four six-level systems in a product basis? Our lower bound is 44. A known construction uses 60. [Technical note and certificate](notes/ame-six-support.md)
- **Planar discrete Brunn–Minkowski conjecture.** The triangulation inequality holds when either summand has exactly one occupied interior point. We also determined the sharp asymptotic minimum for a fixed summand. The general finite conjecture remains open. [Project and current results](notes/arxiv-1812.04117.md)

## Reading and reproducing the work

The catalog records completed answers to independently posed questions. Each paper states its hypotheses, credits earlier results, and identifies the scope of its verification. The joint PDF and standalone TeX source are in [papers/](papers/). The [arXiv-format editions](papers/arxiv/) list Cole Dexter as sole author and disclose the AI contributions. External preprint records are linked in the catalog where available.

- [Lean proofs](proofs/) give the formal declarations. The paper or its companion identifies whether Lean verifies the full theorem, a supporting lemma, or a finite certificate.
- [Checks](checks/), [computations](computations/), and [certificates](certificates/) contain the programs and data used for reproducible calculations. For an example, see the [Rényi proof replay](proofs/renyi-subadditivity-rank-thresholds/README.md).
- [Technical notes](notes/) document partial results and open cases. The [publication review](notes/open-problem-publication-review.md) records source questions, prior work, and verification for the manuscripts.

The [worklog](WORKLOG.md) records the transition to independent research on November 30, 2026. The earlier [accepted-proof inventory](ROOT_RESULTS.md) and [credit audit](notes/left-to-solve-credit.md) are dated historical records.
