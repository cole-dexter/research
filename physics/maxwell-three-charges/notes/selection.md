# Problem selection (2026-12-01)

Brief: choose one long-standing open physics problem where a *complete* resolution is realistic
and would draw attention. Four literature surveys were run (classical/celestial mechanics; quantum
information; mathematical-physics inequalities; conjectures open to counterexample). Survey status
claims came from search summaries; the items marked "verified" below were re-checked by me against
the arXiv abstract or source.

## Main observation

2026 saw a wave of (mostly unrefereed, often AI-assisted) claimed resolutions. Many famous targets
are therefore taken or contested:

| Problem | 2026 status reported by the surveys |
|---|---|
| Smale's 6th problem, n = 5 | three independent claimed proofs (Oct 2026) |
| 4 mutually unbiased bases in dimension 6 | claimed non-existence (computer-assisted), under audit |
| I3322 Bell inequality | claimed resolved |
| 2-copy Werner undistillability | three claimed proofs (July 2026) |
| Hexagonal-lattice universal optimality | reported proved |
| 1D Lieb-Thirring at gamma = 1 | claimed proved (Sept 2026) |
| Thomson problem N = 7, 8 | Lean-verified |
| Polygonal Faber-Krahn; hot spots (planar) | claimed proved |
| PPT-squared | conflicting reports (open in d = 4 vs. disproved in higher dimension) |
| Maxwell's (n-1)^2 conjecture, general n | **disproved** for n = 5 (verified: arXiv:2607.27197) |

## Shortlist of still-open candidates

| Candidate | Age | Feasibility | Impact | Notes |
|---|---|---|---|---|
| **Maxwell's three-charge conjecture** | 1873 | medium-high | medium-high | finite-dimensional; bound 6 proved July 2026 (verified: arXiv:2607.28785); conjecture is 4 |
| Spectral gap of square-lattice AKLT | 1988 | medium | high | finite criterion known, but needs rigorous gap bounds on a 5^100-dimensional patch |
| PPT-squared in d = 4 | 2012 | medium-low | high | status unclear (see above) |
| Saari's conjecture, planar 4-body | 1970 | low-medium | high | huge elimination; not obviously finite |
| AME(8,4) existence | ~2015 | medium-low | medium | 4^8-dimensional search |
| 3-copy Werner undistillability | 2000 | medium | very high | at least five competing preprints |

## Decision

**Maxwell's three-charge conjecture.** Reasons:

1. It is genuinely open (verified against the two July 2026 papers and an arXiv search on
   2026-12-01; no later claim found).
2. It is elementary to state, 150 years old, and carries Maxwell's name; the 2026 disproof of the
   general conjecture makes the three-charge case the natural remaining question ("is Maxwell right
   in the one case he could plausibly have checked?").
3. It is finite-dimensional (two shape parameters and two charge ratios), so either an explicit
   counterexample or a computer-assisted proof would be a complete resolution.
4. The competing candidates either need infeasible computations or are crowded.

Risks: the area is active (the authors of the 12 -> 6 paper, or others, may finish first); the
degenerate strata (nearly collinear charges, vanishing charge ratios) are where a proof is hard.
