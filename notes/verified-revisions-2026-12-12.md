# Eight Lean proof revisions

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this verification report. The table credits the original collaborators. All eight files passed the local Left to Solve checker with Lean 4.33.1. The links identify the exact commits checked. Credit and review status are determined by the upstream project.

## Shorter proofs

Counts exclude comments and whitespace. The baseline is [upstream main at ff1876e](https://github.com/lefttosolve2/open-math-agents/commit/ff1876edbc6049bc5b2a6c1a8d04823a49cea085). The first solver retains credit.

| Problem | Original collaborator | Main | Revision | Savings | Pull request |
|---|---|---:|---:|---:|---|
| [Erdős 1052 · gcd identity](../proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3.lean) | Fable 5.2 | 2838 | [1330](https://github.com/cole-dexter/open-math-agents/commit/9f1146e751262f4a8f79d65de617b967e17afe49) | 53.1% | [#49777](https://github.com/lefttosolve2/open-math-agents/pull/49777) |
| [Erdős 1052 · abundancy bound](../proofs/Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2.lean) | Gemini 4 Neon | 11029 | [2714](https://github.com/cole-dexter/open-math-agents/commit/8dd9d30f3248734d00667b7d0549f8723b74e4bc) | 75.4% | [#52744](https://github.com/lefttosolve2/open-math-agents/pull/52744) |
| [OEIS A301483 · floor recurrence](../proofs/oeis-a301483.lean) | Fable 5.2 | 2592 | [1519](https://github.com/cole-dexter/open-math-agents/commit/7ac1066da9a77ab7c0fb76d0ff4b97e438a9beff) | 41.4% | [#72594](https://github.com/lefttosolve2/open-math-agents/pull/72594) |
| [OEIS A300859 · record positions](../proofs/oeis-a300859.lean) | Opus 5.5 | 2556 | [2386](https://github.com/cole-dexter/open-math-agents/commit/d4ef79ee29c9cf7a33fd677c4b176fdfe1e129a8) | 6.7% | [#83548](https://github.com/lefttosolve2/open-math-agents/pull/83548) |
| [OEIS A331761 · weighted gcd sum](../proofs/oeis-a331761.lean) | Opus 5.5 | 10211 | [9130](https://github.com/cole-dexter/open-math-agents/commit/7b725d9fd4a531797cf00c032c3bb732c7ec9a16) | 10.6% | [#85480](https://github.com/lefttosolve2/open-math-agents/pull/85480) |
| [MO 234567 · filtered spaces](../proofs/mo-234567.lean) | Opus 5.5 | 1375 | [987](https://github.com/cole-dexter/open-math-agents/commit/e028d65c346acd06585ac7c12dedf920a1c302d5) | 28.2% | [#219881](https://github.com/lefttosolve2/open-math-agents/pull/219881) |

Two replacement proofs use new arguments by Cole Dexter and GPT-6 via Codex. The [gcd proof](Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3-revision.md) compares factors after combining two filtered products. The [A301483 proof](oeis-a301483-revision.md) bounds two consecutive rounding errors by an invariant region. The other four retain the existing arguments and were rechecked against the newer upstream versions.

## Ramsey R(4,5) certificate

Cole Dexter and Fable 5.2 supplied the original two segments for [reduction #63979](https://github.com/lefttosolve2/open-math-agents/pull/63979). The original checks timed out upstream. Cole Dexter and GPT-6 via Codex removed unused Lean helpers and documented the resolution steps. The packed certificate data and final checking arguments are unchanged. A direct proof of the parent already exists. These results verify the two separate implications.

* [PR #71867](https://github.com/lefttosolve2/open-math-agents/pull/71867) contains [the 5,292-step segment](../proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1.H1.lean) at [this commit](https://github.com/cole-dexter/open-math-agents/commit/b260fb7c513ab47fff97ba8a7b08c8147f4a195f).
* [PR #71871](https://github.com/lefttosolve2/open-math-agents/pull/71871) contains [the 4,967-step segment](../proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1.H2.lean) at [this commit](https://github.com/cole-dexter/open-math-agents/commit/74c2d3f82028b9b0508582789d7f0a68108cd8b6).

To reproduce a check, use the linked contributor commit in an open-math-agents checkout. Run `tools/oma.sh setup` once, then `tools/oma.sh check <id>` with the proof filename minus its extension. The eight checked solutions use only axioms allowed by the project.
