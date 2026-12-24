# A tight approximation threshold for worst-case total completion time under scenarios

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.worst-case-completion-time-scenariosv1) · [DOI 10.5281/zenodo.25615453](https://doi.org/10.5281/zenodo.25615453)

Cole Dexter and GPT 6.2 Astra are the coauthors and owners of the joint edition.

[Joint PDF](minmax-scenario-completion.pdf) · [Joint LaTeX](minmax-scenario-completion.tex) · [arXiv-format PDF with AI disclosure](arxiv/minmax-scenario-completion.pdf) · [arXiv-format LaTeX](arxiv/minmax-scenario-completion.tex)

**The optimal polynomial-time approximation factor is $m$ on $m$ identical machines, unless $\mathrm P=\mathrm{NP}$.** A common assignment and job order must serve all explicitly listed scenarios. Each scenario skips jobs absent from its subset, and the objective is its total completion time, maximized across scenarios. Bosman and coauthors established the factor two for two machines and left the approximability for more than two machines open. The theorem covers each fixed $m\ge3$ with no bound on the number of scenarios. [Original question, §3 after Proposition 1, p. 10](https://ir.cwi.nl/pub/35685/35685.pdf#page=10)

**Why the lower bound reaches $m$.** Give each hypergraph vertex one unit job and each hyperedge one scenario. The Guruswami–Lee theorem distinguishes two cases at constant uniformity $mQ$. In one case a coloring uses each of the $m$ colors at least $Q-1$ times in every edge. In the other, every coloring with any specified constant number of colors produces a monochromatic edge. The worst-scenario cost in the first case is at most $Y=mQ(Q+1)/2+m(m-1)/2$. A monochromatic edge has cost $N=mQ(mQ+1)/2$. Their ratio tends to $m$ as $Q$ increases. Thus for every constant $0<\eta<m-1$, an $(m-\eta)$-approximation would decide an NP-hard promise problem. The same conclusion holds when the algorithm has a fixed number $b\ge m$ of machines and is benchmarked against the $m$-machine optimum. [Guruswami–Lee, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/043/download/#page=3) · [Archival publication](https://doi.org/10.1007/s00493-016-3383-0)

**Why $m$ is attainable.** Use a single machine in Smith order. For each scenario, take any schedule on $m$ machines and list its jobs by completion time. By the time it has completed a job at time $C$, the total processing time of that job and the jobs before it in this list is at most $mC$. The serial schedule in this order costs at most $m$ times the parallel schedule. Smith order minimizes the cost among all serial orders and restricts to a Smith order in each scenario. The argument also permits arbitrary nonnegative processing times and weights together. [Smith's single-machine rule](https://doi.org/10.1002/nav.3800030106)

Feuerstein and coauthors studied worst-scenario makespan. Sandeep's vector-scheduling instances also give total-completion-time gaps when the machine count grows. The threshold proved here is exact for each fixed machine count with arbitrarily many scenarios. [Feuerstein et al.](https://doi.org/10.1007/s10951-016-0484-y) · [Sandeep, §IV.B](https://doi.org/10.1109/FOCS52979.2021.00033)

## Verification

The Lean certificate verifies the identity between the scaled yes and no costs and the strict separation for rational $\eta$ when $Q\ge m$ and $\eta Q>2(m-1)$. The paper supplies the scheduling reduction and upper bound, and uses the published Guruswami–Lee hardness theorem. [Lean arithmetic certificate](../proofs/minmax-scenario-completion/Gap.lean)

The Python checker enumerates 105,444 near-balanced load vectors, tests 21 explicit strict threshold choices, and compares weighted serial and parallel completion times in 47,025 finite configurations. The examples include ties, rational processing times, a zero processing time and a zero weight. From the repository root, run

```sh
python3 checks/minmax-scenario-completion/verify.py
```

[Standard-library checker](../checks/minmax-scenario-completion/verify.py)

The Lean replay used Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In that Mathlib project run `lake env lean /absolute/path/to/proofs/minmax-scenario-completion/Gap.lean`. The two theorems print their axiom dependencies. Either standalone TeX edition builds with two runs of `pdflatex`.
