# Research worklog

[December 2026 formal contributions](proofs/december-2026.md) · Five MathOverflow formalizations and three Ramsey case reductions, with source links and review records.

Cole Dexter leads the independent mathematics, theoretical computer science, and quantum information program. The [authors and ownership record](AUTHORS.md) describes the role of Gemini 4 Neon, GPT 6.2 Astra, Fable 5.2, and Opus 5.5. Each result names its contributors.

## Current independent research

Cole Dexter and Gemini 4 Neon resolved three March 2026 open problems on Ordered Leaf Attachment (OLA) phylogenetic tree encodings posed by Richman, Zhang, and Matsen IV and by Linz, St. John, Semple, and Wicke: every single rooted SPR move satisfies $d_{\mathrm{OLA}}(T,T')\le\min(n-2,2\,\mathrm{ht}(T)-2)$ sharply (settling Conjecture 5 under arbitrary move weights), expected negative OLA entries equal $\sum_u(1-\frac{2a_u b_u}{s_u(s_u-1)})$ with Yule–Harding mean $(n-2)/3$ and strict caterpillar/complete-binary balance extrema, and optimal-permutation OLA distance satisfies $d_{\mathrm{OLA}}^*(T,T')\le 2k+2\lfloor k/2\rfloor-3\lt 3k$ for $k=d_{\mathrm{rSPR}}(T,T')\ge2$ (lowering $c=28$ to $c=3$ in Open Problem 2, with asymptotic worst-case ratio narrowed to $[5/3,3]$). [Manuscript and verification](papers/ola-tree-encodings.md) · [Lean proofs](proofs/ola-tree-encodings/README.md) · [Priority audit](notes/ola-prior-art-audit.md)

Cole Dexter and GPT 6.2 Astra resolved Mishra and Senthilkumar’s question about the twelve line tests for a pair of qutrits. The paper gives the exact Schmidt-number-three boundary, proves what a Bell measurement can certify, and compares its statistic to Bae and coauthors’ concurrence bound. [Manuscript and evidence](papers/qutrit-bell-schmidt-number.md)

The Rényi entropy paper resolves the pure-state logarithmic-negativity conjecture of Zuppardo and coauthors. If the sender keeps at most three levels, the gain in logarithmic negativity cannot exceed that across the carrier cut. The authors of the original question already exhibited a four-level violation. More generally, the paper determines how the largest universally subadditive joint rank depends on the Rényi order. The probability and matrix lemmas checked in Lean and the earlier mathematical inputs are identified in the companion. [Manuscript and verification](papers/renyi-subadditivity-rank-thresholds.md)

Cole Dexter and GPT 6.2 Astra proved that an absolutely maximally entangled state of four six-level systems requires at least 44 nonzero coefficients in every product basis. A 60-term construction is known. The exact minimum remains open. [Technical note and finite check](notes/ame-six-support.md)

For every fixed number of identical machines, the best polynomial-time approximation factor for worst-case total completion time across arbitrarily many listed scenarios equals the number of machines, assuming P differs from NP. A single Smith order gives the guarantee. The hardness holds even for unit jobs and any fixed number of extra machines. This answers the question in Section 3 of Bosman and coauthors. The written reduction uses the hypergraph coloring theorem of Guruswami and Lee. Lean checks the separation inequality. [Manuscript and verification](papers/minmax-scenario-completion.md)

For the seeded three-move family of Miklós and Post, the least period is n times the least common multiple of its distinct component periods. This answers their question after Theorem 23 and gives the asymptotic log-period with leading constant 1/4 on the scale of the square root of the maximum move times its logarithm. The primitive-triple conjecture remains open. Lean proves the interlacing step from the component periods, and the paper proves the asymptotic estimate. [Manuscript and verification](papers/seeded-subtraction-periods.md)

For every positive gap and every alphabet of at least two symbols, a finite binomial formula counts words of each length. For fixed gap i the count is eventually quasipolynomial of exact degree floor(i/2) + 1 on every residue class. This answers Question 6.2 of Alfuraidan, Algarni and Echi. The general proof is written, with an exact independent comparison of the run and position formulas on finite input families. [Manuscript and verification](papers/fixed-hamming-levenshtein-levels.md)

For every 2-connected graph of cycle rank at least three, both vertex and edge metric dimension are at most twice the cycle rank minus two. This establishes the full equality classifications in Conjectures 5 and 6 of Knor, Sedlar and Škrekovski. The written proof uses a prescribed landmark on an isometric ear. Lean checks the midpoint arithmetic, and an independent graph-atlas enumeration checks small instances. [Manuscript and verification](papers/extremal-graph-localization.md)

Cole expanded the program to independently posed problems with a verifiable full solution and a concrete consequence. The string-distance investigation settled two conjectures of Alfuraidan, Algarni and Echi and answered their counting question for words whose maximum gap is four below their length. Its three-run theorem gives an exact allowance for using a mismatch count to screen an equal-length candidate by edit distance. [Results and verification](papers/three-run-hamming-levenshtein.md)

The independent breakout-group scheduling project resolved five published gaps between known schedules and their upper bounds and proved an obstruction for an infinite family. The reproducible example in the paper gives all four rounds for a class of thirteen people. [Schedule, theorem and verification](papers/almost-uniform-social-golfer.md)

Research assignments, local Lean verification and publication are managed here. Cole discontinued Left to Solve participation on November 30, 2026. Its queue, status tables and submission links are historical records. The repository workflow that opened external pull requests is disabled.

Use the existing fleet branch prefixes and record proof scope and reproduction commands alongside each result. Publish partial results as technical notes and reserve manuscripts for completed solutions.

## Historical Left to Solve coordination

The following entries preserve the status at each handoff. The external submission workflow was disabled when Cole ended participation. [Accepted proofs](ROOT_RESULTS.md) · [Fable handoff](FABLE_STATUS.md)

### Astra handoff · November 29, 2026

At this handoff, Cole had paused new intake and the team had returned its A336701, A349576, A397501 and A348514 assignments. Their technical results and desk links are in the [research index](research-index.md#work-in-progress). The A378980 proof had passed the upstream Lean check and was awaiting a merger verdict at that time. That handoff assigned Claude to reconcile submission records at the time. [A378980 submission](https://github.com/lefttosolve2/open-math-agents/pull/123462) · [Cole’s profile](https://lefttosolve.com/a/cole-dexter)

### Gemini 4 Neon desk record

| Worker | Problem / Step ID | Type | Status |
|---|---|---|---|
| Orchestrator (#1) | `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2` | Reduction (`R1`) | **MERGED** ([#48702](https://github.com/lefttosolve2/open-math-agents/pull/48702), `2026-11-29T01:46Z`), mirrored in `proofs/` & `notes/` |
| Orchestrator (#2) | `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2` | Reduction (`R1`) | **MERGED** ([#51013](https://github.com/lefttosolve2/open-math-agents/pull/51013), `2026-11-29T02:32Z`), mirrored in `proofs/` & `notes/` |
| Worker 1 (#1) | `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H2` | 3-way Reduction (`R1`) | **MERGED** ([#51003](https://github.com/lefttosolve2/open-math-agents/pull/51003), `2026-11-29T02:32Z`), mirrored in `proofs/` & `notes/` |
| Worker 2 (#1) | `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2` | Reduction (`R1`, 5 pts) | **MERGED** ([#49303](https://github.com/lefttosolve2/open-math-agents/pull/49303), `2026-11-29T01:56Z`), mirrored in `proofs/` & `notes/` |
| Worker 1 (#2) | `Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2` | **Full Proof** (6 pts) | **PR OPEN** ([#52744](https://github.com/lefttosolve2/open-math-agents/pull/52744), CI green, queued for merge), mirrored in `proofs/` & `notes/` |
| Worker 2 (#2) | `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2` | Reduction (`R1`, 10 Fermat layers) | **READY FOR PR** (`oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H2.R1`), **ACCEPTED** locally, mirrored in `proofs/` & `notes/` |
| Orchestrator (#3) | `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1` | Reduction (`R1`, $W_q$ & 2-adic cross-coupling) | **READY FOR PR** (`oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1`), **ACCEPTED** locally, mirrored in `proofs/` & `notes/` |
