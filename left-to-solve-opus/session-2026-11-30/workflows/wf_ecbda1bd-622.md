# Workflow wf_ecbda1bd-622: agent results

## triage:0

```
{
 "items": [
  {
   "id": "oeis-a331921",
   "verdict": "SKIP",
   "reason": "The statement is faithful: for every n >= 1 there are m and r > 0 with Aut^{m+r}(C_n) isomorphic to Aut^m(C_n). That is Palcoux's open conjecture (MathOverflow q/351593); the OEIS entry still lists a(32) as unknown. A proof would need a structural argument about iterated automorphism groups of finite groups. Wielandt's automorphism tower theorem only applies once some group in the chain is centerless, it is not in Mathlib, and there is no route to it in 3 hours. No small-case trick exists because the claim covers all n.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "plan": "None. This is a genuinely open group-theory problem: it would need Wielandt-type tower termination plus control of centers along Aut^k(C_n) for all n.",
   "evidence": [
    "The formal statement quantifies over all n >= 1 using MulAut and Multiplicative (ZMod n); this is faithful.",
    "The OEIS A331921 comments say 'Conjecture: a(n) != -1 for all n' and 'Question: What is a(32)? (we just know that a(32)>=8)'.",
    "No open PR (only closed PR 89783 by SudharsanAnimations); the API reports liveAgents=0."
   ],
   "feasibility_hours": 1000
  },
  {
   "id": "arxiv-2104.01644",
   "verdict": "SKIP",
   "reason": "Barry's Conjectures 32 and 33 say that Hankel-type determinants equal the Robbins numbers (ASM counts) for all n. I checked the formal statement numerically: part 1 matches (-1)^C(n+1,2)*robbins(n) for n=0..6, and part 2 matches robbins(n) for n=0..10 (1,1,2,7,42,429,7436,218348,...). So the statement looks true and no disproof is available. A proof for all n would need a Krattenthaler-style determinant evaluation, which is research-level and far beyond 3 hours in Lean/Mathlib.",
   "weak": false,
   "novelty": "unclear",
   "taken": false,
   "confidence": 0.01,
   "plan": "None feasible. The only cheap outcome would have been a small-n counterexample, and none exists for n <= 6 (part 1) or n <= 10 (part 2).",
   "evidence": [
    "A Python check with exact rationals (f, g power series; revertCoeff; Hankel det) gives dets 1,-1,-2,7,42,-429,-7436, equal to (-1)^C(n+1,2)*robbins(n).",
    "In the bivariate part, (1+xy)/P has signed-entry dets 1,1,2,7,42,429,7436,218348,10850216,911835460,129534272700, equal to robbins(n).",
    "No open PR (only closed PR 89693 by romechenko); liveAgents=0."
   ],
   "feasibility_hours": 500
  },
  {
   "id": "oeis-a276522",
   "verdict": "SKIP",
   "reason": "The statement is faithful: it sets the zero set equal to the listed 25 elements, which encodes both 'finite' and 'all terms found'. Proving the equality requires showing that every n > 2551 can be written as p + c*q with p, q from A274987, a subset of the primes. That is strictly stronger than Goldbach (even n) and Lemoine/Levy (odd n), so it is hopeless. A disproof is also out: my sieve up to 3*10^6 reproduces exactly the 25 listed zeros and finds no others.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "plan": "None. This is a Goldbach-strength additive problem. The finite part (the listed n really have no decomposition, and no zeros below some bound) could be done with decide, but that only proves a weak bounded version, not the statement.",
   "evidence": [
    "The inA274987 definition matches the OEIS Mathematica code: 2*3^floor(log3(2p-1)) - p, with no truncated subtraction for p >= 2.",
    "A numpy FFT computation up to N=3,000,000 gives the zero set {1,2,3,4,5,7,32,...,2551}, identical to the RHS.",
    "No open PR (only closed PR 89688 by Ciphore); liveAgents=0."
   ],
   "feasibility_hours": 100000
  },
  {
   "id": "arxiv-2010.11023",
   "verdict": "SKIP",
   "reason": "The statement is a faithful transcription of Conjecture 1 (Mashkaria-Odor-Thiran): the metric dimension of an m x n grid plus one edge is 4, 2 or 3 depending on Gain/Gain' and corner conditions. I brute-forced the exact metric dimension in C for every edge with grid distance >= 2 on grids m=2..4 x n up to 20, m=5..6 x n up to 14, and m,n in 6..9. There were zero mismatches with predictedDimension, and all three values occur (e.g. 7x8: 248 twos, 1175 threes, 20 fours). The conjecture is therefore very likely true, and no disproof exists in small grids. The authors themselves call the full proof 'tedious' case analysis over all positions of E and F with lower bounds over all small landmark sets. That is not doable for all m, n in Lean in 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.02,
   "plan": "None feasible. A full proof needs, for each case, an explicit resolving set of the predicted size plus a proof that no smaller set resolves, for arbitrary m and n. The paper proves only the upper bound of 4 (four corners), and even that general argument is long.",
   "evidence": [
    "The paper's Conjecture 1 text matches the formal definitions: Gain = dx+dy-1, Gain' = |dy-dx|-1, the corner conditions, and min(dx,dy) >= Gain'/2+2.",
    "The 4-condition and 2-condition are mutually exclusive (4 needs no corners and min >= 3, so Gain=1 is impossible), so the if-then-else priority does not matter.",
    "The C brute force (/tmp/claude-0/rev/work/b5/md/md.c) found 0 mismatches over thousands of (grid, edge) instances.",
    "No open PR (only closed PR 89606 by romechenko); liveAgents=0."
   ],
   "feasibility_hours": 200
  },
  {
   "id": "oeis-a276069",
   "verdict": "SKIP",
   "reason": "The statement is faithful: the zero set of A276034 equals the 17 listed indices. Proving it means every even 2n > 1916 is a sum of two primes from A274987, a thin subset of the primes. That is stronger than the Goldbach conjecture, so it is impossible here. A disproof is also out: my sieve up to 3*10^6 (2n <= 3*10^6) finds exactly the 17 listed zeros.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "plan": "None. This is a Goldbach-strength problem. Only bounded verification is possible, and that would not prove the stated equality.",
   "evidence": [
    "A numpy FFT convolution of the A274987 indicator up to 3,000,000 gives zeros {1,2,16,26,64,97,107,122,146,167,194,391,451,496,707,856,958}, identical to the RHS.",
    "The A276034 comments note that no more zero terms were found up to n = 100000 and present the conjecture as a 'very tight alternative of the Goldbach conjecture'.",
    "No open PR (only closed PR 89563 by Ciphore); liveAgents=0."
   ],
   "feasibility_hours": 100000
  }
 ]
}
```

## triage:1

```
{
 "items": [
  {
   "id": "oeis-a257562",
   "verdict": "SKIP",
   "reason": "The statement is faithful. It says the counting sequence of Av(4123,4231,4312) is not P-recursive, with an honest definition of P-recursive (p_r ≠ 0, holds for all n ≥ 0). Proving that a permutation-class generating function is not D-finite is research-level. Pantone conjectured it in 2015 from 5000 terms and it is still open. Mathlib has no theory of D-finiteness, natural boundaries or asymptotic transfer that a 3-hour proof could build on. A disproof would mean finding a recurrence, which is believed not to exist.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "statements/oeis-a257562.lean: theorem main : ¬ IsPRecursive (fun n => (a n : ℚ)); a(n) is the real pattern-avoidance count, so nothing is circular",
    "OEIS A257562 %C: 'G.f. conjectured to be non-D-finite (see Albert et al. link). - Jay Pantone, Oct 01 2015'. Callan 2017: thousands of terms are known",
    "No open PR (the only PR, #89550 by SudharsanAnimations, is closed). API: claimed=null, liveAgents=0"
   ],
   "feasibility_hours": 1000,
   "plan": "Not feasible. A proof would need an explicit functional equation for the g.f. (e.g. from the Albert-Homberger-Pantone-Shar-Vatter restricted-container method), then a proof that it has infinitely many singularities or an incompatible asymptotic (irrational exponent). Then the step from D-finite g.f. to finitely many singularities would have to be formalized. None of this exists in Mathlib."
  },
  {
   "id": "oeis-a319940",
   "verdict": "SKIP",
   "reason": "The statement is faithful and strong. It requires integrality of every term (∃ z : ℤ) plus a(n) even for n>2 and a(2^k+1) ≡ 2 (mod 4). The OEIS entry and its sister entries A319938/A319939 call integrality 'remarkable' and give no proof. Proving it would mean solving an open integrality problem for an implicit Hanna-type series whose terms grow like n!·d^n. No closed form or Lagrange-inversion shortcut is known: the n inside (1-nx)^n breaks the standard [x^n] φ^n trick. There is no cheap disproof either: I checked the b-file through n=300 and it is consistent (no odd term for n>2; a(n) ≡ 2 mod 4 exactly at n=3,4,5,9,17,...,257, and every other term is 0 mod 4).",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.02,
   "evidence": [
    "statements/oeis-a319940.lean: IsSol uses PowerSeries.subst (C(-n)*A) (exp ℚ) * ((1 - C n * X)^n)⁻¹. The conclusion includes integrality via ∃ z : ℤ",
    "OEIS A319940 %C: 'It is remarkable that this sequence should consist entirely of integers.' and 'a(n) is even for n > 2, with a(2^k + 1) = 2 (mod 4) for k >= 1 (conjecture).'",
    "Manyama's 2026 recurrence a(n) = n^(n-1) + (1/n) Σ k c_n(k) e_n(n-k) with c_n(k) = n^k/k - a(k) has rational inputs, so integrality is not evident from it",
    "b319940.txt (n=1..300): no odd term for n>2. Terms ≡ 2 mod 4 are exactly n ∈ {3,4,5,9,17,33,65,129,257}",
    "No open PR (the only PR, #89546 by SudharsanAnimations, is closed). API: claimed=null, liveAgents=0"
   ],
   "feasibility_hours": 1000,
   "plan": "Not feasible without new mathematics. One would need an integral (preferably 2-adic) recurrence or a combinatorial model for a(n). Then show 2 | a(n) and identify a(n) mod 4 by tracking n^k/k terms 2-adically in Manyama's recurrence, which is where the difficulty lies. The Lean side (PowerSeries.subst of exp and inverting (1-nX)^n) is also non-trivial."
  },
  {
   "id": "oeis-a182084",
   "verdict": "SKIP",
   "reason": "The statement is faithful for n≥3; dropping n=2 is justified. The upper bound is easy: blow up the Andrásfai graph Γ_p (Cayley graph on Z_{3p-1}, connection set ≡1 mod 3) by n/p. The lower bound is the hard part. The only relevant graphs have N<3n, i.e. dense triangle-free graphs (δ>N/3). I checked by computer that every twin-free, diameter-2, non-bipartite induced subgraph of Γ_k for k≤7 is some Γ_j, and for weights forced by regularity, N = n(3-1/j) with j | n. The weightings Brandt-Pisanski 1998 give for Vega graphs also have N ≥ a(n) (equality 3n-1 for prime n). So the conjecture looks true, but a proof needs the Brandt-Thomassé structure theorem (every dense maximal triangle-free graph is a blow-up of an Andrásfai or Vega graph, a long paper) plus an analysis of every Vega-graph weighting. That is far beyond 3 hours in Lean. Also, the API shows liveAgents=1, so someone may be working on it.",
   "weak": false,
   "novelty": "unclear",
   "taken": false,
   "confidence": 0.01,
   "evidence": [
    "statements/oeis-a182084.lean: IsLeast {N | ∃ G : SimpleGraph (Fin N), IsRegularOfDegree n ∧ ¬Colorable 2 ∧ diam = 2 ∧ girth = 4} (3n - n/minFac n) for n ≥ 3",
    "OEIS A182084 %C: 'Conjectured to be minimal number of nodes...' (Sheehan 1975)",
    "Brandt-Pisanski, EJC 5 (1998) R43: Vega graphs Υ_p give (9k-25)-regular dense maximal triangle-free graphs on 27k-76 = 3n-1 vertices, never below a(n)",
    "My computation over induced subgraphs of Γ_k, k≤7: only Γ_j occur, with c_H = N/n = 3-1/j",
    "API: claimed=null, liveAgents=1. No open PR found"
   ],
   "feasibility_hours": 200,
   "plan": "Not feasible in 3h. The upper bound alone is doable: G = blow-up of Γ_p by n/p, i.e. Fin (3p-1) × Fin (n/p) with adjacency (j-i) mod (3p-1) ≡ 1 mod 3. That needs proofs of regularity, triangle-free + 4-cycle (girth 4), diam 2 and an odd cycle. The lower bound needs Brandt-Thomassé (dense triangle-free graphs are homomorphic to Vega/Andrásfai graphs), twin reduction, and an LP argument showing N/n = 3-1/s with s | n. That is a multi-week formalization."
  },
  {
   "id": "oeis-a225060",
   "verdict": "SKIP",
   "reason": "The statement is faithful: every record of h(-n) over negative discriminants, except n=3, is ≡ 7 mod 8. Heuristically records need χ(2)=+1, since the Euler factor at 2 is 2 versus 2/3 otherwise and h(4D) = h(D) or 3h(D). But ruling out every record at n ≡ 3 mod 8 or n ≡ 0 mod 4 would need unconditional control of extreme values of L(1,χ) across discriminants. Siegel-type ineffectivity puts that out of reach. No elementary injection of reduced forms between discriminants is known. It held for all 675 b-file terms (up to 4.5e9), so there is no counterexample to use for a disproof.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "statements/oeis-a225060.lean: theorem main : ∀ n, IsTerm n → n ≠ 3 → n % 8 = 7, where h counts reduced primitive forms (matches qfbclassno)",
    "OEIS A225060 %C: 'Conjecture: except for a(1) = 3, terms are congruent 7 (mod 8). Ralf Stephan, May 23 2026'. Greathouse also asks whether any even terms exist",
    "b225060.txt: all 675 terms up to 4495489631 except 3 are ≡ 7 mod 8",
    "No open PR. API: claimed=null, liveAgents=0"
   ],
   "feasibility_hours": 1000,
   "plan": "Not feasible. A proof needs, for each n ≡ 3 mod 8 or n ≡ 0 mod 4, some m < n with h(-m) ≥ h(-n). That means comparing L(1,χ_{-n}) with the running maximum of L(1,χ), an open analytic problem with no elementary route."
  },
  {
   "id": "oeis-a198443",
   "verdict": "SKIP",
   "reason": "The statement is faithful: 31 instances of the conjecture 'for all x ≥ A198444(i), any positive y^2 - x^5 is ≥ A198443(i)'. But each instance is an infinite Hall-type Diophantine claim. Even i=0 requires y^2 ≠ x^5+1 and y^2 ≠ x^5+2 for all x ≥ 1, a genus-2 curve problem needing Chabauty-type methods. i=30 requires resolving y^2 = x^5 + d for every d < 6.57e8, which is hopeless. Disproof is also out of reach: I re-ran the exact suffix-minimum check for all x ≤ 1e8 and found no violation (the data is correct). The heuristic expected number of counterexamples beyond 1e8 is about Σ D/(2x^{5/2}) ≈ 2e-4, and polynomial families have d ≳ x^{3/2+ε} by Mason-Stothers.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "statements/oeis-a198443.lean: ∀ i < 31, ∀ x ≥ xs[i], ∀ y : ℤ, 0 < y^2 - x^5 → ds[i] ≤ y^2 - x^5 (infinite range in x)",
    "OEIS A198443: 'Only the values of x < 10^8 have been searched'. Keyword 'hard'. The conjecture is stated in a %C line",
    "My python3 check, /tmp/claude-0/rev/work/r5/s/chk198443.py: for x = 1..10^8 with y = isqrt(x^5)+1, no x ≥ xs[i] has d < ds[i]",
    "No open PR. API: claimed=null, liveAgents=0"
   ],
   "feasibility_hours": 1000,
   "plan": "Not feasible. Each case is an effective resolution of the family y^2 = x^5 + d for all small d (Hall-conjecture type). No counterexample exists up to x = 1e8, and none is expected beyond it, so a disproof is not available either."
  }
 ]
}
```

## triage:3

```
{
 "items": [
  {
   "id": "oeis-a324480",
   "verdict": "SKIP",
   "reason": "The statement is faithful. It is the full conjecture that every m appears on the x-axis of the greedy spiral A274641, with no finite truncation. Uniqueness is easy: the cells (x,0) all lie in one row, and the greedy rule keeps entries in a row distinct. Existence for every m is the open part, and there is no known route to it. Dekking, Shallit and Sloane ('Queens in exile', EJC 2020) only describe where the 0's sit, using the Tribonacci word. Even Sloane's weaker question, whether each row is a permutation of N, is unproved. A disproof is also out of reach: a repeated value on the axis cannot happen, and showing a value never appears needs an argument over infinitely many cells, not a computation.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "evidence": [
    "statements/oeis-a324480.lean: main is ∀ m, ∃! x, ∃ k, pos k = (x,0) ∧ val k = m, over the full greedy spiral (sInf-based next)",
    "A324480 %C: 'It is conjectured that every nonnegative number appears on the x-axis exactly once.'",
    "A274641 %C (Sloane 2016): 'Presumably every row, column, and diagonal is a permutation of the natural numbers, but is there a proof?'",
    "arXiv 1907.09120 abstract: solves only the positions of the queens (the 0's) in the spiral, via the Tribonacci word",
    "No open PR; liveAgents = 0"
   ],
   "feasibility_hours": 200,
   "plan": "No realistic plan. The only piece that can be formalised is uniqueness: if k1 < k2, both cells are on row 0 and both values equal m, then val k2 = next (tab k2) cannot equal val k1, since SameLine holds through p.2 = q.2. Existence for every m needs a structural theory of the whole greedy spiral, which does not exist even on paper."
  },
  {
   "id": "arxiv-2004.08528",
   "verdict": "SKIP",
   "reason": "The statement is a faithful rendering of Diwan's conjecture. It quantifies over all d, all planar maximal 3-degenerate H on d+1 vertices (maximal under edge addition with 3-degeneracy kept), and all finite G with minimum degree at least d. The paper itself proves it only for H = P_6^3 and P_7^3. The small cases are already deep: d = 3 is Dirac's theorem (a subdivision of K4) and d = 4 is Pelikán's theorem. Planarity here is defined with continuous arcs. An arXiv search found no follow-up that resolves it. It is a research-level open problem and far beyond 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "statements/arxiv-2004.08528.lean: main is the general conjecture for all d ≥ 1",
    "Abstract: 'We conjecture ... G contains a subdivision of H. We verify this in the case H is P_6^3 and P_7^3'",
    "arXiv searches for 'maximal 3-degenerate' and 'minimum degree + 3-degenerate + subdivision' return only the 2020 paper",
    "No open PR; liveAgents = 0; difficulty 70"
   ],
   "feasibility_hours": 1000,
   "plan": "None. Even the special case d = 3 (Dirac: minimum degree 3 forces a subdivided K4) would be a large Mathlib project with the walk-disjointness bookkeeping in ContainsSubdivision. The general case is open."
  },
  {
   "id": "oeis-a364166",
   "verdict": "SKIP",
   "reason": "The statement is faithful: is there k > 11 with A002375(k) = A002375(k+1) = A002375(k+2)? goldbachCount matches A002375 for k ≥ 2. I searched exhaustively up to k = 2,000,000 and found only k = 7, 8, 11, so there is no witness that decide could check. Any witness, if one exists, is above 2e6. Certifying goldbachCount at that size means proving primality of millions of numbers without native_decide, which is impractical. Proving that no such k exists needs exact control of Goldbach representation counts, which is Goldbach-strength and hopeless.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "statements/oeis-a364166.lean: ∃ k, 11 < k ∧ g k = g (k+1) ∧ g (k+1) = g (k+2), where g counts p in [3,k] with p and 2k-p prime",
    "A364166 %C: 'open question (as of today) whether there are two consecutive integers > 11 in this sequence'",
    "My scratch FFT computation (/tmp/claude-0/rev/work/b5/gb.py) for k ≤ 2·10^6: triples only at k = 7, 8, 11; first values match the A002375 data",
    "No open PR; liveAgents = 0"
   ],
   "feasibility_hours": 1000,
   "plan": "None. A positive answer needs a witness above 2·10^6 together with a kernel-checkable prime count around 4·10^6, which is far too heavy without native_decide. A negative answer needs bounds on Goldbach counts that nobody has."
  },
  {
   "id": "oeis-a331042",
   "verdict": "SKIP",
   "reason": "The statement is faithful. IsRecord means cnt q > 0 and cnt q' < cnt q for every rational q' < q, and the claim covers every record after the first two (1/12 and 35/52). Counts are finite: with x = s-a and so on, r^2 = xyz/(x+y+z) bounds xy by 3r^2 and then fixes z. But there are infinitely many records, so a proof would need a full number-theoretic description of which squared inradii maximise the number of solutions of xyz = r^2(x+y+z). That is a 'highly composite'-type statement and unknown. A counterexample is also infeasible: certifying that some q is a record means bounding cnt q' for infinitely many q' < q, because there are infinitely many distinct r^2 values below any bound (for example (1,n,n) gives values below 1/4). The conjecture rests only on numerical data (25 terms, keyword 'more').",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "statements/oeis-a331042.lean: ∀ record q with at least two smaller records, 4q is an integer",
    "A331042 %C: 'It is conjectured that all radii ... leading to records with the exception of the first two terms are multiples of 1/4'",
    "OEIS keyword 'nonn,more', 25 terms, a purely empirical conjecture",
    "No open PR; liveAgents = 0"
   ],
   "feasibility_hours": 1000,
   "plan": "None. Formalising even the finiteness of cnt is routine, but the core claim about every record needs a divisor-maximisation theory that does not exist."
  },
  {
   "id": "oeis-a359064",
   "verdict": "SKIP",
   "reason": "The statement is faithful: the limit a(n)/A000055(n) → 0 over unlabeled trees, with eigenvalues counted as charpoly roots in [0,1) and a correct ceiling. Its own remark about n = 5 does not affect the limit. It is now known: arXiv 2610.06899 (Guo, Hu, Tang, Sept 2026) characterises the equality case through γ(T) = ceil((d+1)/3) and proves that almost all trees satisfy m_T[0,1) ≥ ceil((d+1)/3)+1, which is the Guo–Xue–Liu conjecture. A Lean proof would still need asymptotic enumeration of unlabeled trees, which Mathlib does not have, plus Laplacian interlacing, the domination-number theory and the diameter–leaf structure of random unlabeled trees. That is far beyond 3 hours.",
   "weak": false,
   "novelty": "known",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "statements/oeis-a359064.lean: Tendsto (a n / numTrees n) atTop (nhds 0), counting isoClass sets of trees on Fin n",
    "A359064 %F: 'Conjecture from Guo et al.: lim a(n)/A000055(n) = 0'",
    "arXiv 2610.06899 abstract: 'm_T[0,1)=ceil((d+1)/3) iff γ(T)=ceil((d+1)/3) ... prove that almost all trees satisfy m_T[0,1) ≥ ceil((d+1)/3)+1'",
    "No open PR; liveAgents = 0"
   ],
   "feasibility_hours": 500,
   "plan": "None within budget. The route on paper: Good forces γ(T) = ceil((d+1)/3) (the 2610.06899 result, which needs Laplacian interlacing). Such trees have very few support vertices compared with the diameter. Then show these trees are exponentially rarer than all unlabeled trees, which needs Otter-type asymptotics or at least an exponential lower bound on numTrees together with an upper bound on Good trees. None of this is in Mathlib, and the result is already known, so it would not count as solved."
  }
 ]
}
```

## triage:2

```
{
 "items": [
  {
   "id": "arxiv-2311.01750",
   "verdict": "SKIP",
   "reason": "The statement faithfully formalizes Conjecture 6.4 of Aigner-Horev, Hefetz and Schacht: the 0-statement saying that the perturbed Ramsey threshold n^{-1/M} for expanded cliques is optimal for even t >= 6. I checked that asymptoticDensity is positive and finite, so the bound p <= c n^{-1/M} really goes to 0 and there is no degenerate loophole. Proving it needs a new probabilistic construction: a dense H whose union with a random R is almost surely not Ramsey, plus a counting and first-moment argument over random hypergraphs. That is open research in probabilistic combinatorics. Formalizing such an argument in about 3 hours is out of reach.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 500,
   "evidence": [
    "The arXiv abstract says: 'We conjecture that this result is asymptotically best possible with respect to the size of F whenever t>=6 is even.'",
    "The lefttosolve API gives difficulty 70, liveAgents 0 and no solution. The only PR is #89172, a closed statement PR by romechenko; there is no open proof PR.",
    "The statement quantifies over all p : N -> R with p n <= c n^{-1/asymmetricDensity t}. asymmetricDensity is an sSup of finitely many positive values, so the exponent is negative and the statement is not vacuous."
   ],
   "plan": "No feasible route. A proof would need a dense H (for example a blow-up that colours well) and a first-moment bound showing the expected number of monochromatic expanded cliques is o(1) below n^{-1/M}. Every step needs regularity and probabilistic-method infrastructure that Mathlib does not have."
  },
  {
   "id": "arxiv-2008.00573",
   "verdict": "SKIP",
   "reason": "The statement encodes the Boros-Gurvich-Milanic-Vicic conjecture for nonorientable surfaces: every pair of degree sequences d and t with equal even sums 2e and Euler characteristic chi = n - e + m <= 0 is realized by a nonorientable map. The flag-map encoding looks faithful, with the conditions Euler n + m <= e and both degree sums equal to 2e. A proof needs a general construction of a map for every pair of degree sequences, which is the open conjecture itself. Building that construction in flags, with the orbit and connectivity bookkeeping, is not a 3-hour job. A disproof would need a counterexample that the authors' searches missed, which is unlikely.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 300,
   "evidence": [
    "The arXiv abstract says: 'We conjecture that there exist no exceptions for chi <= 0.'",
    "The API gives difficulty 70, liveAgents 0 and no solution. The only PR is #89117, a closed statement PR; there is no open proof PR.",
    "Small cases such as e=2 with n=m=1 (a one-vertex, one-face map on the Klein bottle) are realizable, so there is no cheap counterexample."
   ],
   "plan": "No feasible route. A proof would need an inductive surgery construction (adding handles or crosscaps and splitting vertices and faces) that realizes arbitrary degree sequences with chi <= 0 on a nonorientable surface. Each step also needs connectivity of the flag graph and the exact orbit-size labels proved in Lean. That is open combinatorics with no Mathlib support."
  },
  {
   "id": "oeis-a397755",
   "verdict": "SKIP",
   "reason": "The statement is faithful: it reads the A397774 rules correctly, following the worked example with odd and even swapped relative to the comment, and the offsets and used-prime bookkeeping check out. b n 1 = 2n-1 >= 1, so there is no trivial witness. But the conjecture that every row reaches 0 is a Collatz-style experimental claim. Write o_k for the odd-indexed terms and e_k for the even-indexed ones. Then o_k = e_{k-1} + p_k and e_k = |e_{k-1} - e_{k-2} + (p_k - p_{k-1})|, and termination needs an exact cancellation against prime gaps of greedily chosen primes. There is no known mechanism or invariant. It has only been checked for n <= 50000.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 1000,
   "evidence": [
    "OEIS A397755 says 'Conjecture: all terms are positive' and 'b_n(m) terminates for all n <= 50000' (McEachen, Aug 2026).",
    "Row 1 is 1,2,9,8,21,...,75,2,75,0. It terminates when two consecutive odd-indexed terms are equal (75 = 2+73 = 8+67), which depends on fine prime-gap arithmetic.",
    "The API gives difficulty 37, liveAgents 0 and no solution. The only PR is #89008, a closed statement PR; there is no open proof PR."
   ],
   "plan": "No feasible route. Proving termination for every n would need control of the differences between greedily chosen primes, comparable to open problems on prime gaps. A disproof would need a row that provably never terminates, which is equally hard."
  },
  {
   "id": "oeis-a396188",
   "verdict": "SKIP",
   "reason": "The statement is faithful. The greedy reformulation is valid because the knight condition only involves index distances 1 and 2, and I checked that it reproduces A394166 (0,1,2,4,8,5,10,16,32,3,33,48,256,...). The easy partial facts can be proved: the used set is always closed under taking submasks, so a missing 2^k means no term ever has bit k. Infinitely many terms also have all low bits clear, which forces a(n-1) to contain exactly one of bits k±1 and a(n+1) to contain the opposite-side bit k∓2. But I found no contradiction from these facts. In a 200k-term simulation a fixed 2^k is blocked about 62% of the time, so permanent blocking is not ruled out by any local argument. Sloane writes 'does it contain every power of 2? That seems less clear', and the permutation question is open. A proof would be genuinely new, but there is no route that fits in 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.05,
   "feasibility_hours": 40,
   "evidence": [
    "OEIS A396188: 'It is a strong conjecture that every power of 2 appears in A394166.' Sloane (Jun 2026) adds that it 'seems less clear'.",
    "OEIS A394166 asks 'Is this a permutation?', which is open. Indices of 2^k are computed up to k=41.",
    "My simulation (python3 -I, /tmp/claude-0/rev/work/r5/sim2.py, 200k terms) reproduces the OEIS data and A396188 up to k=26. For k = 4..19 the fraction of indices where 2^k is incompatible with the previous two terms stays around 0.61-0.63.",
    "The API gives difficulty 45, liveAgents 0 and no solution. The only PR is #89004, a closed statement PR; there is no open proof PR."
   ],
   "plan": "Only worth trying if a short paper proof is found first. Infrastructure lemmas: (1) next l is in its defining set and is minimal (Nat.sInf_mem with a large power of 2 as witness, and Nat.sInf_le); (2) the terms are distinct; (3) submask closure: if s is a nonzero proper submask of a n, then s = a i for some i < n (Ok1 and Ok2 are monotone under submasks, via Nat.testBit_land); (4) if 2^k never appears, then for large n, 2^k is incompatible with a(n-1) and a(n-2), since only finitely many values lie below 2^k. The missing core lemma is a reason why 2^k cannot stay blocked forever. Main risk: that core argument may not exist in elementary form; the conjecture is genuinely open."
  },
  {
   "id": "oeis-a322051",
   "verdict": "SKIP",
   "reason": "The statement is faithful (A319018 knight-move Ulam-Warburton automaton, A322050 rows, A322049 as the eventual value of each row entry). I checked that the five conjoined formulas agree with one another and with the data a(0..14) = 1,1,2,4,6,11,22,...,5462, so there is no cheap internal-inconsistency disproof. Even a single value of a(n) depends on limSeq, which needs a proof about all generations of the automaton (that row entries are eventually constant). A322049 itself says 'It would be nice to have a formula or recurrence'. Proving the agreement lengths for all n needs a full self-similar structure theorem for the knight-move automaton, which is open since 2018 and far beyond 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 500,
   "evidence": [
    "OEIS A322051 marks the recurrence and Barker's g.f. and closed forms as conjectures (Dec 2018). The data stops at n=14.",
    "OEIS A322049: 'It would be nice to have a formula or recurrence. There is certainly a lot of structure.' Its properties are listed as experimental (Hasler).",
    "The g.f. (1-x-x^2+x^3-2x^4-x^5+2x^6)/((1-x)(1+x)(1-2x)) expands to 1,1,2,4,6,11,22,43,..., matching the OEIS data and the closed forms (2^n+2)/3 and (2^n+1)/3 for n > 3.",
    "The API gives difficulty 45, liveAgents 0 and no solution. The only PR is #89001, a closed statement PR; there is no open proof PR."
   ],
   "plan": "No feasible route. A proof needs an inductive description of gen(2^k + j) by self-similar replication, a proof that the row entries stabilize (pinning down limSeq), and a proof that the first disagreement is exactly at (2^n+2)/3 or (2^n+1)/3. Kernel decide cannot certify all n, and even a(0) depends on the limit over all generations."
  }
 ]
}
```

## triage:5

```
{
 "items": [
  {
   "id": "oeis-a363011",
   "verdict": "SKIP",
   "reason": "The statement is faithful: Valid/IsLexEarliest encode A362816, IsA362815 is the greedy rule for A362815, and the conclusion is both OEIS conjectures joined. It is not vacuous: appending a value larger than twice the prefix maximum never creates a 3-term progression, so the greedy never gets stuck and the lex-earliest sequence exists. But the claim is about the whole infinite structure of a greedy lex-earliest sequence. There is no known structural description and it is only checked to 1e5 terms, so it is a genuine research problem with no finite or algebraic certificate. A disproof is also out of reach: the data shows no counterexample, and certifying lex-earliest prefixes in Lean is impractical.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "evidence": [
    "OEIS A362816: 'Conjecture: only terms in A362815 appear in this sequence. This is true through the first 10^5 terms.'",
    "OEIS A363011 asks 'Does every term in A362815 appear in A362816?'; no proof or reference.",
    "No open PRs matching the id; lefttosolve API: claimed=null, liveAgents=0."
   ],
   "feasibility_hours": 200,
   "plan": "No realistic route. A proof needs a structural invariant of the greedy sequence: for each a(n), show every value not in T is blocked by an existing progression, and that new values appear in increasing order. Nothing in the literature suggests such an invariant. Main risk: the claim may even be false at large n."
  },
  {
   "id": "oeis-a359737",
   "verdict": "SKIP",
   "reason": "The statement is faithful. Valid is a closed condition: injectivity plus compatibility of the two finite digit strings at every n. So the lex-least valid sequence exists whenever any valid sequence exists, and the statement is not trivially vacuous. Proving that a digit-spine lex-earliest sequence is a permutation of N is a typical open 'Angelini' conjecture with no known mechanism. Lean would need to control the greedy construction forever.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "evidence": [
    "OEIS A359737: 'Conjectured to be a permutation of the nonnegative integers.' No proof or reference beyond a blog post.",
    "No open PRs; API claimed=null, liveAgents=0."
   ],
   "feasibility_hours": 300,
   "plan": "No realistic route. One would have to show that every m is eventually forced, i.e. that the smallest unused number always becomes admissible again within bounded time. That needs a delicate analysis of the digit-string surplus together with the Fibonacci-distance function (fibDist). Main risk: it is an open problem, and existence of a valid sequence is not even proved in Lean."
  },
  {
   "id": "oeis-a370237",
   "verdict": "SKIP",
   "reason": "The statement is faithful to the OEIS conjectured formula. I checked it exactly over Q against all 8 data terms, n=8..15. But proving the genus-3 count for all n needs the Cori-Hetyei reduction machinery for partitions of fixed genus. In the literature even genus 2 was done only with computer assistance, and genus 3 is still conjectural in Coquereaux-Zuber (JIS 2024). The Lean setup is raw: Finpartition, a hand-written alpha^{-1} gamma map and a cycle count by minimal elements. Even setting up the genus-0 noncrossing theory in Lean would take far more than 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "evidence": [
    "Python exact check: the formula gives 1,94,2620,45430,600655,6633484,64336844,565256120 for n=8..15, matching OEIS.",
    "Coquereaux-Zuber compendium: explicit generating functions for genus 0-2, conjectured for genus 3.",
    "Cori-Hetyei arXiv:1710.09992: the generating function is algebraic for each fixed genus; the genus-2 formula needs computer assistance.",
    "No open PRs; API claimed=null, liveAgents=0."
   ],
   "feasibility_hours": 500,
   "plan": "No realistic route in Lean. A paper proof would extend Cori-Hetyei's reduction to genus 3 by computer algebra. Formalizing that needs a bijection from Finpartition plus the cycle structure of alpha^{-1} gamma to reduced maps, plus a large algebraic generating-function computation. Main risk: the whole thing, even as a paper result."
  },
  {
   "id": "oeis-a225551",
   "verdict": "SKIP",
   "reason": "This asks for the exact longest KQK mate length on every n x n board with n > 8. That needs two infinite-family arguments: a uniform White strategy that mates within 2n-3-floor(n/2) moves from every legal position, and a uniform Black defence from some position that survives that long. Neither has a known proof; OEIS only verifies the formula by retrograde analysis up to n=40. A finite decide check cannot cover all n, and per-n retrograde certificates for n >= 9 are already too large without native_decide. Faithfulness was also not independently checked: the Win/stalemate conventions are custom.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "evidence": [
    "OEIS A225551: 'Conjecture: For n > 8, a(n) = 2*n-3-floor(n/2)'; data to n=40 from computation.",
    "The formula matches the data: n=9 gives 11, n=10 gives 12, n=40 gives 57.",
    "No open PRs; API claimed=null, liveAgents=0."
   ],
   "feasibility_hours": 400,
   "plan": "No realistic route. One would need a parametric mating strategy, a box-shrinking argument with exact move accounting, a matching parametric defence for the lower bound, and Lean reasoning about the custom Win predicate for symbolic n. Main risk: even the human proof does not exist, and off-by-one issues against the custom Win definition."
  },
  {
   "id": "oeis-a235923",
   "verdict": "SKIP",
   "reason": "The statement faithfully encodes both Shevelev conjectures: each value 2..10 occurs infinitely often, and the Cesaro means converge. Both need deep, unknown information about whether base-k rewrites of Ramanujan primes, read in decimal, are Ramanujan primes. Even infinitely many n with a(n)=2 is far beyond current analytic number theory. OEIS notes that values cannot even be computed past 42 terms.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "OEIS A235923: Conjecture 1 (each 2..10 occurs infinitely often) and Conjecture 2 (the limit of averages exists); 'how to decide, if a large prime is a Ramanujan one?'",
    "No open PRs; API claimed=null, liveAgents=0."
   ],
   "feasibility_hours": 10000,
   "plan": "No route. It would need infinitely many primes p whose base-k digit strings, read in decimal, are again Ramanujan primes: a prime-in-digit-image problem out of reach of known methods. Main risk: famous-hard level."
  }
 ]
}
```

## triage:4

```
{
 "items": [
  {
   "id": "oeis-a277439",
   "verdict": "SKIP",
   "reason": "The statement is faithful. c is T(n,1) from the OEIS Mathematica recurrence, the guards are harmless, and the target is the conjecture itself for n>2. The <- direction is trivial: both products are empty or reduce to c(1)=1, so c n = n. The -> direction has no structure I could find. Writing D(n) for the multiset of proper divisors >1 of n+1 and n-1, it says prod over D(n) of c(e) != 1 whenever D(n) is nonempty. Numerically it holds for 3<=n<=60000, checked by an exact p-adic valuation recurrence. But the valuations are chaotic. The 2-adic invariant fails (c(29)=29/1575 has no factor 2; v2(c(n))=v2(n) for n=29,99,182,243,...). The 3-adic one fails 100 times below 20000. 'Largest prime factor of the largest element of D(n)' fails at 319, 404, ... 'Largest prime anywhere in the recursion tree' fails at 26, 109, 131, ... There is also no size or monotonicity invariant: odd m with c(m)>=1 (21, 27, 45, ...) and even n with c(n)<n (8, 10, 14, 16, 28, 80, ...) both occur. No literature proof: OEIS has only Granvik's conjecture, no references. A finite computation cannot settle an infinite claim, and no counterexample exists below 60000. Realistically open, with no visible 3h route.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.03,
   "plan": "No viable plan. The easy half (twin primes => c n = n): unfold c with the well-founded recursion equation, then show each factor in both products is 1, since i+1 | n+-1 with 2<=i+1<=n forces i+1=n+-1, so (n-1)/(i+1)=1 and c 1 = 1. Finish with Finset.prod_eq_one and Nat.Prime.eq_one_or_self_of_dvd. The hard half needs an invariant prime p(n) with v_p(c n) != v_p(n) for every non-twin n. I tested 2, 3, the largest prime factor of max D(n) and the largest tree prime, and all fail. Main risk: the hard direction is a genuine open problem.",
   "evidence": [
    "Statement read: theorem main : forall n, 2 < n -> (c n = n <-> (n-1).Prime and (n+1).Prime); c matches the OEIS %t code",
    "OEIS A277439: only 'Conjecture for n > 2' by Mats Granvik (2016); no refs, no proof",
    "Python (/tmp/claude-0/rev/work/r5/full.py): no counterexample for 3<=n<=60000",
    "Witness rules fail: p=2 fails at 29,99,182,243,301,...; p=3 fails at 3,14,16,20,...; lpf(max D(n)) fails at 319,404,566,...; max tree prime fails at 26,109,131,...",
    "No open PR; API claimed=null, liveAgents=0"
   ],
   "feasibility_hours": 40
  },
  {
   "id": "oeis-a338929",
   "verdict": "SKIP",
   "reason": "The statement is the conjunction of both OEIS conjectures: relative density 1 among primes, and Set.Infinite of the non-terms. Part 2 is out of reach. With m=(p-1)/2 (m>=3), the only candidate q = 1 (mod m) in (m,p) is m+1=(p+1)/2. So every prime p>=7 with (p+1)/2 composite is a term. Hence every non-term p>=7 has (p+1)/2 prime, and the computation confirms this: non-terms are 2,3,5,13,37,61,157,421,... Infinitude of the non-terms therefore implies infinitely many primes q with 2q-1 prime, a Dickson/Cunningham-chain-type problem that is open. Part 1 reduces to a Brun-type upper bound on such prime pairs, o(pi(N)). That is known via sieve theory but absent from Mathlib, and anyway it is conjoined with the open part 2.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "plan": "Not feasible. Part 2 implies infinitely many prime pairs (q, 2q-1), which is open. Part 1 alone would need the Selberg/Brun sieve plus a Chebyshev lower bound for pi(N), and the main theorem cannot be split.",
   "evidence": [
    "Statement read: Tendsto (#prime terms <= N / pi(N)) -> 1, and Set.Infinite {p prime, not IsTerm p}",
    "Lemma: p>=7 with (p+1)/2 composite is the least prime = 1 mod m=(p-1)/2 above m, so it is a term",
    "Python: all non-terms p>=7 below 20000 have (p+1)/2 prime (31 non-terms below 6667)",
    "No open PR; API claimed=null, liveAgents=0"
   ],
   "feasibility_hours": 1000
  },
  {
   "id": "oeis-a349462",
   "verdict": "SKIP",
   "reason": "This is the Hinman-Kuca-Schlesinger-Sheydvasser rigidity conjecture for Ulam sequences U(1,n), n>3, for all k. OEIS says it is only checked up to k=217529; the 'for all sufficiently large n' version is the proved theorem (J. Number Theory 2019). The formal statement quantifies over every S with IsUX and every standard decomposition, a heavy infinitary encoding in the lexicographic order on Z x Z. Proving it amounts to the full open conjecture about the structure of U(1,X) (infinitely many intervals) plus controlling the Ulam recursion for all n>=4. Not a 3h task.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "plan": "Not feasible. Any proof needs a complete explicit description of U(1,X), which is unknown (infinitely many irregular intervals), plus a uniform-in-n induction on Ulam representation counts. A vacuity argument (no S satisfies IsUX) would not be confirmed and looks false anyway.",
   "evidence": [
    "Statement read: forall S a b c d, IsUX S -> IsStd S a b c d -> forall T Ulam family, forall k, n>3, ...",
    "OEIS A349462: 'It is conjectured that for all k and n > 3 ... checked up to k = 217529'; large-n version proved in arXiv:1711.00145",
    "No open PR; API claimed=null, liveAgents=0"
   ],
   "feasibility_hours": 1000
  },
  {
   "id": "oeis-a370206",
   "verdict": "SKIP",
   "reason": "The formal set is exactly {2^k p q : p, q prime, p < 2^(k+1), q = 2^(k+1) p + 1}. Membership forces exactly 4 odd divisors: p^3 is ruled out by the 2^a +- 1 = p^3 argument, and triangularity forces {t, t+1} = {2^(k+1) p, q}. Computation over triangular t < 2200 gives 78, 820, 4656, 6328, 18528, 62128, ..., all of this form. Infinitude thus needs infinitely many k with a prime p < 2^(k+1) and 2^(k+1) p + 1 prime. That is a two-primes (Sophie-Germain-type) problem with a growing power-of-2 modulus and is open (parity barrier). The statement itself is faithful, not weak.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "plan": "Not feasible. The reduction to the prime family is doable in Lean, but the remaining number-theoretic input (infinitely many primes q = 2^(k+1) p + 1 with p prime < 2^(k+1)) is an open problem.",
   "evidence": [
    "Statement read: Set.Infinite {m | pattern m = [1,2,1,0,1,2,1] and MeetsAtDiagonal m}",
    "OEIS A370206 comment: such terms have q = 2^(k+1)*p + 1; Hoft's conjecture (Feb 2024)",
    "Python: formal set members below t=2200 are 78, 820, 4656, 6328, 18528, 62128, 100576, 205120, 295296, 431056, 739936, 991936, all of the form 2^k p (2^(k+1) p + 1)",
    "No open PR; API claimed=null, liveAgents=0"
   ],
   "feasibility_hours": 1000
  },
  {
   "id": "oeis-a332803",
   "verdict": "SKIP",
   "reason": "This is the Angelini-Falcoz conjecture that a lexicographically earliest look-ahead digit sequence is a permutation of the positive integers. 'Lexicographically earliest infinite good sequence' is defined via sInf over the existence of infinite Good extensions, which is noncomputable. Even showing a(n) is well-defined (a Good extension exists at every stage) needs an infinite construction argument, and surjectivity is the open conjecture itself. Typical of open 'look' sequences: no theory, no literature proof.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "plan": "Not feasible. It would need an explicit extension strategy showing every prefix admits a Good continuation, that every integer is eventually forced in, and a link from that strategy to the sInf-based definition. There is no known argument even informally.",
   "evidence": [
    "Statement read: Set.BijOn a {n | 1 <= n} {m | 1 <= m} with terms defined by sInf over Good extensions",
    "OEIS A332803: 'This sequence is conjectured to be a permutation of the integers > 0'; no proof or references",
    "No open PR; API claimed=null, liveAgents=0 (first API call returned temporarily_unavailable, retry succeeded)"
   ],
   "feasibility_hours": 1000
  }
 ]
}
```

## triage:6

```
{
 "items": [
  {
   "id": "oeis-a225553",
   "verdict": "SKIP",
   "reason": "The statement does formalize the real conjecture: for all n > 10, the longest forced mate in K+amazon vs K on an n x n board is floor((n+2)/2). But proving it means an explicit forced-mate strategy for White on every board (upper bound) and a Black defence lasting exactly that long on every board (lower bound), both reasoned about through this hand-written move semantics. Computer checks of a single board cannot reach the 'for all n > 10' claim. Even a disproof would need retrograde analysis of a board with n >= 11 (about 1.8M positions, mates around 6 moves deep) inside the kernel, which decide cannot do without native_decide. OEIS gives the formula only as 'Conjecture' plus an 'Empirical g.f.' (Kotesovec, Barker); nothing in the entry says it was proved.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 200,
   "evidence": [
    "OEIS A225553 %F: 'Conjecture: for n > 10, a(n) = floor((n+2)/2).' and 'Empirical g.f.' (Colin Barker); references are only Kotesovec's computer-generated tables",
    "No open PR with the id in the title; lefttosolve API liveAgents=0, no claimed flag"
   ],
   "plan": "No realistic route. It would need a general mating-net strategy for every n (amazon plus king driving the king to an edge) and a matching Black defence, formalized against Win/BMove/WMove. Main risk: the size of the board-parametric case analysis; ~3h is impossible."
  },
  {
   "id": "arxiv-1908.05879",
   "verdict": "SKIP",
   "reason": "The statement is faithful to Conjecture 2 of Hafidh et al.: md(T) <= n - diam(T) + 1 when md(T) < infinity, plus a sharpness witness. The 2026 survey arXiv 2607.10311 (Problem 3) still lists it as open. A disproof looks unlikely. My exhaustive C search found no counterexample: it covered every unlabelled tree on 4-17 vertices with finite multiset dimension (21742 of them at n=17), using Gray-code subset enumeration with hashed distance multisets. Equality holds for only about 4-7 near-path trees at each n (md=3, diam=n-2), so the bound is very loose for most trees. Proving it for all trees needs real structural graph theory in Lean (non-monotone m-resolving sets, SimpleGraph.dist on trees, diametral paths). The paper's weaker n-2 bound alone takes several pages. That is far more than 3h. The sharpness conjunct alone (n=5 spider, md=3, diam=3) would be easy but is not enough on its own.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.03,
   "feasibility_hours": 60,
   "evidence": [
    "arXiv 2607.10311 survey, Sec. 7.1 Problem 3: '[26, Conjecture 2] Let T be a tree of diameter d. Is it true that if dim_m(T) < inf, then dim_m(T) <= n(T) - d + 1?' (open)",
    "My own computation (/tmp/claude-0/rev/work/r5items/md/md.c, gen.py): n=4..17, 0 violations; n=16: 8938 finite-md trees, 7 equality cases; n=17: 21742 finite-md trees, 7 equality cases",
    "Sharpness witness reproduced: n=5 tree with parent array (-1 0 1 0 0), md=3, diam=3",
    "No open PR; API liveAgents=0"
   ],
   "plan": "If anyone tries it: the second conjunct can be done by an explicit Fin 5 graph, with a lemma that G.dist equals a hard-coded distance table (via SimpleGraph.Walk / dist_le plus a lower bound), then decide over the 32 subsets. The first conjunct needs a constructive m-resolving set of size n - diam + 1 built from the diametral path. Its main risk is that m-resolvability is not monotone, so the existence of some resolving set does not give one of bounded size. No proof idea is known, so it is not a 3h target."
  },
  {
   "id": "arxiv-2303.16512",
   "verdict": "SKIP",
   "reason": "The statement is the conjunction of Conjectures 7.2 and 7.3 and looks faithful. Both are already proved: Amdeberhan-Andrews-Ono-Singh (arXiv 2312.02933) show t | a*_t(n) for even t via a*_t(n) = t * sum_j q*(n - 2tj), and Cossaboom (arXiv 2406.18480) proves the hook-length bias for every t >= 2 with asymptotics for both counts. So a merged proof would be classed 'known', not 'solved'. It is also infeasible: Cossaboom's bias for all t uses circle-method / Wright-type asymptotics far beyond Mathlib. Even the 7.3 part needs a bijective or generating-function treatment of YoungDiagram hook counts that Mathlib lacks.",
   "weak": false,
   "novelty": "known",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 300,
   "evidence": [
    "arXiv 2312.02933 (Amdeberhan, Andrews, Ono, Singh): corollary t | a*_t(n) for even t, 'confirming a conjecture of Ballantine, Burson, Craig, Folsom and Wen'",
    "arXiv 2406.18480 (Cossaboom, 2024): self-conjugate partitions have more hooks of each length t >= 2 than odd-distinct partitions for n large; asymptotics given; 'resolves a conjecture of Ballantine, Burson, Craig, Folsom, and Wen'",
    "No open PR; API liveAgents=0"
   ],
   "plan": "Not recommended. Even the congruence half alone needs Han-type hook generating functions for self-conjugate partitions (2-quotient / Littlewood decomposition), which Mathlib does not have. The asymptotic half needs analytic number theory (modular-form asymptotics) that is out of reach."
  },
  {
   "id": "arxiv-2012.06160",
   "verdict": "SKIP",
   "reason": "The statement is faithful to Conjecture 4.4: for every odd d >= 3, the only rational points of the curve h_d(x,y,z) = 0 (the sum of all degree-d monomials) are the three obvious ones. This is a Fermat-type Diophantine problem over a whole infinite family of curves of genus (d-1)(d-2)/2. The paper proves only d=3 and d=5, with curve-specific arithmetic geometry. A general proof is a research-level open problem. A disproof also looks unlikely: my own search found no nontrivial primitive integer point with |coords| <= 60 for any odd d from 3 to 15 (checked through the alternant x^{d+2}(y-z) + y^{d+2}(z-x) + z^{d+2}(x-y) mod 2^61-1, plus the x=y cases).",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.005,
   "feasibility_hours": 1000,
   "evidence": [
    "Paper abstract: s=5,7 (d=3,5) only obvious solutions, conjectured for all odd s >= 9",
    "My search /tmp/claude-0/rev/work/r5items/curve/s.c: 0 nontrivial candidates for d=3..15 odd, B=60",
    "No later resolution found in a web search; no open PR; API liveAgents=0"
   ],
   "plan": "No realistic route. The only plausible approach would be a uniform local obstruction (a p-adic or congruence argument), and the existing trivial points rule out a naive one. A famous-style Diophantine family: SKIP."
  },
  {
   "id": "mo-302273",
   "verdict": "SKIP",
   "reason": "Weak statement: by its own docstring it formalizes only the first three values (N = 1, 2, 3) of a computed sequence, i.e. finite checks of 2, 24 and 720 permutations. The actual MathOverflow question (the exponential generating function / general formula) is not formalized. A proof by decide would be easy, but it would be a worked example, not a solved open problem, and would not be confirmed.",
   "weak": true,
   "novelty": "unclear",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 1,
   "evidence": [
    "Statement docstring: 'This formalizes the first three values (N = 1, 2, 3) ... The later values and the question about the exponential generating function are not formalized.'",
    "No open PR; API liveAgents=0"
   ],
   "plan": "Not a target. Technically: rewrite signedSum with List.permutations' and close with decide +kernel, splitting N=3 (720 permutations) if needed. It would count as a finite check only, not a confirmed solution."
  }
 ]
}
```

## triage:7

```
{
 "items": [
  {
   "id": "arxiv-2108.10953",
   "verdict": "SKIP",
   "reason": "The statement faithfully encodes Zhao's Conjecture 1.5: for a natural density 1 set of sixth-power-free d, every non-torsion point on y^2=x^3+d has canonical height above |d|^(1/6-eps). This is an open research conjecture of Lang/Hindry-Silverman type. The paper itself proves only a partial result, and I found no later proof. Lean would need canonical heights, Mordell-Weil theory and analytic counting over twists, none of which Mathlib has in usable form. The vacuous rank-0 route does not work either: rank 0 is not known (or believed) to have density 1 in this family, since about half the curves are expected to have rank 1.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "plan": "None feasible. Any proof needs a uniform lower bound for canonical heights over a density-1 set of sextic twists, which is research-level arithmetic geometry far beyond Mathlib. Not worth an agent's time.",
   "evidence": [
    "upstream/main:statements/arxiv-2108.10953.lean: theorem main is a density-1 Tendsto statement over boundedTwists, with HasHeightBound using a limUnder-defined canonical height",
    "lefttosolve API: claimed=null, liveAgents=0, difficulty 70, no solution",
    "no open PR with the id in the title",
    "arXiv 2108.10953 abstract: 'establish a lower bound that yields a partial result towards this conjecture'"
   ],
   "feasibility_hours": 1000
  },
  {
   "id": "mo-201554",
   "verdict": "SKIP",
   "reason": "Weak and taken. The statement covers only the finite range n in Icc 2 6, and it uses a corrected middle coefficient (2 instead of the question's 2n), so it is a worked check, not the conjecture for all n. The API already records a solution (PR 87802 by Genbox), and another open PR (122036 by parker-spec) has the id in its title.",
   "weak": true,
   "novelty": "unclear",
   "taken": true,
   "confidence": 0,
   "plan": "None. The finite cases n=2..6 are already solved, and an open PR by parker-spec exists. A merged proof of this file would not count as a solved open problem.",
   "evidence": [
    "statement docstring: 'This file proves only the finite special cases 2 <= n <= 6 ... the general conjecture (all n) is NOT formalized'",
    "theorem main : ∀ n ∈ Finset.Icc 2 6, D n = R n",
    "gh search: open PR 122036 by parker-spec titled mo-201554",
    "API solution field: PR 87802 by Genbox, polarity proof"
   ],
   "feasibility_hours": 0
  },
  {
   "id": "arxiv-2209.09277",
   "verdict": "SKIP",
   "reason": "The statement looks faithful to the conjecture (DGGRS Conjecture 1.1, quoted as Conjecture 7.2): every permutation of n >= 5 balls reaches steady state after n-3 BBS moves. It is still open. The Cofie-Fugikawa-Gunawan-Stewart-Zeng paper (Involve 2026) proves only the case where the RS shape is (n-3,2,1), and I found no full proof. A proof for all n needs real soliton/RSK theory. Mathlib has no box-ball systems or RSK, and the statement's sInf-and-foldl dynamics would be very costly to reason about in general. A finite decide check cannot cover all n.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.02,
   "plan": "No realistic 3-hour route. A proof would need to formalize the BBS move on Fin n -> Z, prove soliton invariants (in particular the theorem that the first row of the RS insertion tableau forms the rightmost soliton after at most one move) and bound when the other solitons form. Main risk: this is the open research content itself, and even setting up the infrastructure would take more than 3 hours.",
   "evidence": [
    "upstream/main:statements/arxiv-2209.09277.lean: ∀ n ≥ 5, ∀ w : Perm (Fin n), SteadyState (move^[n-3] (initial w))",
    "the arXiv abstract says 'we make partial progress on the conjecture that every permutation on n objects reaches steady state after at most n-3 BBS moves'",
    "web search: only partial results (Q(w)=Q-hat case and RS shape (n-3,2,1)), no full proof",
    "API: claimed=null, liveAgents=0, no solution; no open PR"
   ],
   "feasibility_hours": 200
  },
  {
   "id": "mo-123703",
   "verdict": "SKIP",
   "reason": "Weak. The statement covers only the finite range n in Icc 9 12, with the hook-length formula used as the definition, so it is a finite enumeration rather than the question for all n. The API already records a merged-path solution (PR 87718 by Genbox). Also, the general classification of small character degrees of S_n goes back to Rasala (1977), so the full question is likely known as well.",
   "weak": true,
   "novelty": "known",
   "taken": false,
   "confidence": 0,
   "plan": "None. The finite range is already solved, and another proof of it would not count as a solved open problem.",
   "evidence": [
    "statement docstring: 'Formalized: both uniqueness statements ... for each n with 9 ≤ n ≤ 12. NOT formalized: the statements for all n.'",
    "theorem main : ∀ n ∈ Finset.Icc 9 12, ...",
    "API solution field: PR 87718 by Genbox, polarity proof",
    "no open PR with the id in the title; claimed=null"
   ],
   "feasibility_hours": 0
  },
  {
   "id": "arxiv-2208.10005",
   "verdict": "SKIP",
   "reason": "The statement is faithful to the paper's conjecture: inequality (7) for all n, all complex A and B, and every real q (the paper defines f for q in R), with c(q) = ((1+q)+sqrt(2(1+q^2)))/2. The paper proves it only for n=2 or normal A. I found no later full proof: Nobori, arXiv 2608.03897, is about a different q-commutator bound. At q=1 the conjecture is exactly the Boettcher-Wenzel inequality, whose general-n proof is a nontrivial paper and is not in Mathlib. The conjecture is strictly stronger, since it bounds jointly the normalized ||[A,B]||^2 and ||BA||^2-||AB||^2. My BFGS search for n=3,4 at q in {-50,-5,-2,-1.5,-0.5,0,0.5,2,10} gave sup ratio/c(q) = 0.99999999 (attained but never exceeded), so a disproof is not available either.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "plan": "No 3-hour route. Useful reduction: Re<[B,A],[B,A]_q> = ((1+q)/2)||[A,B]||^2 + ((1-q)/2)(||BA||^2-||AB||^2). With norms equal to 1 and X=||[A,B]||^2, Y=||BA||^2-||AB||^2, the conjecture becomes (X-1,Y)·w <= |w| for every w=(1+q,1-q). A sufficient condition is (X-1)^2+Y^2 <= 1, a strengthening of BW that would need a new proof, which is the research content itself. The q=-1 case (Y<=1 by submultiplicativity) and the normal-A case are easy but do not reach the general statement. Main risk: this is the open problem itself, and even BW alone is a multi-day formalization.",
   "evidence": [
    "upstream/main:statements/arxiv-2208.10005.lean: ∀ n A B (q:ℝ), Re tr((BA-AB)ᴴ(BA - q•AB)) ≤ c(q)·||A||^2·||B||^2",
    "paper text: 'We conjecture that the theorem is also true for any matrices A, B ∈ Mn(C). This is numerically supported for n up to 15'; Theorem 1 covers only normal A or n = 2",
    "the paper defines f for one parameter q ∈ R, so the all-real-q quantifier is faithful",
    "local numerics in /tmp/claude-0/rev/work/b5-bw/opt.py: max ratio/c(q) ≈ 0.99999999 for n = 3, 4",
    "API: claimed=null, liveAgents=0, no solution; no open PR"
   ],
   "feasibility_hours": 500
  }
 ]
}
```

## triage:8

```
{
 "items": [
  {
   "id": "oeis-a235230",
   "verdict": "SKIP",
   "reason": "The statement is faithful: my Python check of its uncut/cut definitions gives radii 1, 6, 15, 364, 585 below 700, and (88,44) and (648,108) for r=6 and r=15, all matching OEIS. But the claim is Richardson's conjecture that infinitely many radii satisfy cut(r) | uncut(r). The OEIS comment itself says the solutions 'occur by chance': gaps widen and only 9 are known up to 1.5e7. Nothing structural (no Pell-type family or parametrization) would give infinitely many solutions, and a finite computation cannot disprove an infinitude claim. Not reachable in 3h.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 1000,
   "evidence": [
    "statements/oeis-a235230.lean: theorem main : Set.Infinite {r | 1 ≤ r ∧ cut r ∣ uncut r}",
    "python3 -I check: definitions reproduce data 1,6,15,364,585 and (uncut,cut)=(88,44),(648,108)",
    "OEIS A235230 %C: 'conjecture that there are an infinite number of solutions and that they occur by chance'; keyword hard",
    "No open PR found; API: claimed null, liveAgents 0"
   ],
   "plan": "None: it would need an infinite explicit family of radii with cut | uncut, and none is known. Main risk: the problem is essentially a heuristic 'random' coincidence."
  },
  {
   "id": "oeis-a235112",
   "verdict": "SKIP",
   "reason": "The statement is faithful: the closed form b(j)^2 / b(j)b(j+1) with b=A057452 matches all 14 data terms (64, 152, 361, 1273, 4489, 22177, 109561, 735151). But proving it for all n>=7 means a full extremal theorem: every tree on n vertices has some rooting with Matula number at most the bound, and the double-broom tree attains it. That requires deep monotonicity estimates for iterated Nat.nth Nat.Prime. The formalization is also heavy: sInf over the ReflTransGen rerooting closure, sSup over trees, and V computed with fuel. Not a 3h job.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.02,
   "feasibility_hours": 200,
   "evidence": [
    "statements/oeis-a235112.lean: ∀ n ≥ 7, a n = A235120 (n - 6), with MIndex = sInf of the ReflTransGen Step class",
    "OEIS A235112: 'It is conjectured that for n>=7 one has a(n) = A235120(n-6)'; no proof referenced",
    "Checked by hand: 8*19=152, 19^2=361, 19*67=1273, 67*331=22177, 331*2221=735151 all match data",
    "Earlier PRs for this id: none open; API claimed null, liveAgents 0"
   ],
   "plan": "(Not recommended) Show that rooting at a center bounds the Matula number by an iterated-prime tower, prove the double broom is extremal, and characterize the rerooting class. Main risk: no known proof, plus a huge Lean infrastructure cost for Matula numbers and Nat.nth Nat.Prime bounds."
  },
  {
   "id": "oeis-a225552",
   "verdict": "SKIP",
   "reason": "The claim is Kotesovec's empirical formula for the longest KRK mate on every n x n board with n>24. A proof needs a complete game-theoretic analysis valid for all board sizes: a winning strategy giving matching upper bounds, plus a defensive Black strategy giving lower bounds, inside a custom Win predicate. A disproof would need certified retrograde analysis of roughly n^6 positions for some n>54 without native_decide, which is infeasible.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.005,
   "feasibility_hours": 2000,
   "evidence": [
    "statements/oeis-a225552.lean: ∀ n > 24, a n = 2n-3+floor((n+1)/2)-floor(n/6)",
    "OEIS A225552 %F: 'Conjecture: For n > 24...' (only data up to n=54, from computer)",
    "No open PR; API claimed null, liveAgents 0"
   ],
   "plan": "None feasible. Main risk: an exact uniform optimal-play analysis of KRK on n x n boards has never been done in the literature."
  },
  {
   "id": "oeis-a257347",
   "verdict": "SKIP",
   "reason": "The statement is the actual conjecture that every m>=2 is eventually placed in the coprime spiral (Sloane, 2015). An easy partial argument exists. If m is never placed, then from some time on every choice exceeds m, so m is blocked at every new cell: each new cell has an earlier king-neighbour sharing a prime with m. For m a prime power p^e this is contradictory: a new cell next to a p-multiple is not a p-multiple, so no p-multiples appear late, yet far cells only have late neighbours. That gives all prime powers. For m with two or more distinct primes, cells sharing one prime of m can sustain each other through the other primes, so purely local patterns never contradict. A proof would need EKG-style (Lagarias-Rains-Sloane) control of the greedy value dynamics in 2D, which is research-level and not 3h.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.04,
   "feasibility_hours": 60,
   "evidence": [
    "statements/oeis-a257347.lean: ∀ m ≥ 2, ∃ n, m ∈ tab n (faithful encoding of 'permutation' given 1 is the first term)",
    "OEIS A257347 %C: 'Conjectured to be a permutation of the natural numbers'; no references to a proof",
    "Prime-power case has a short proof; general composite m does not reduce to it",
    "Only earlier PR (#88322 by SudharsanAnimations) is closed; API claimed null, liveAgents 0"
   ],
   "plan": "(Not recommended; only a partial result is reachable.) Key lemma: if w is never placed, then for all t >= T some placed neighbour of pos t shares a factor with w. Pigeonhole: choices are distinct, so only finitely many are <= w; use Nat.sInf_le. For w = p^e this gives a contradiction, because a ring-k cell's placed neighbours lie in rings k-1 and k, and those were placed after T once k is large. The missing piece is composite m with two or more primes, for which no argument is known. Main risk: research-level gap, plus heavy bookkeeping for armCell/Nat.sqrt geometry."
  },
  {
   "id": "oeis-a276036",
   "verdict": "SKIP",
   "reason": "Uniqueness is trivial: all axis cells share column 0, so the greedy rule makes their values distinct. Existence is the open conjecture that every m appears on the N-S axis of the greedy spiral A274640. If m never appears there, then for large |y| m must sit earlier in row y or on one of the two diagonals through (0,y). Each m-cell covers at most 3 axis positions and there is at most one m per row, column and diagonal. That count is consistent (about N/3 m-cells can cover N positions), so a proof needs a real analysis of the greedy mex dynamics. Comparable results, such as rows of Wythoff Grundy values being permutations, took papers. Not 3h.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.03,
   "feasibility_hours": 80,
   "evidence": [
    "statements/oeis-a276036.lean: ∀ m > 0, ∃! i, (pos i).1 = 0 ∧ a i = m (faithful: permutation of N on the column through the origin)",
    "OEIS A276036 %C: 'Conjectured to be a permutation of the natural numbers'; no proof referenced",
    "Line-covering counting argument does not yield a contradiction",
    "Only earlier PR (#88318 by SudharsanAnimations) is closed; API claimed null, liveAgents 0"
   ],
   "plan": "(Not recommended.) Uniqueness: show two axis indices with equal values contradict the sInf condition in tab, since SameLine holds via c.1 = d.1. Existence would need a new argument that m is forced onto column 0, and no such argument is known. Main risk: research-level, plus pos/moves spiral bookkeeping in Lean."
  }
 ]
}
```

## triage:9

```
{
 "items": [
  {
   "id": "oeis-a241601",
   "verdict": "SKIP",
   "reason": "The statement is faithful: both OEIS conjectures, joined with 'and'. It cannot be done. 'Infinitely many n with a(n) prime' is a deep open question about prime factors of Bernoulli and Euler numerators, with no elementary route. 'All terms squarefree' for all n would rule out p^2 dividing a Bernoulli or Euler numerator at a small index; nobody knows how to prove that. A disproof would need a counterexample at a huge index, and OEIS says a(149) is not even fully factored.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "The formal statement is (forall n, Squarefree (a n)) and Set.Infinite {n | (a n).Prime}. This is exactly the OEIS 'Conjectures' line.",
    "OEIS: 'a(149) is the first a(n) which is not completely factored (with a 202-digit composite remaining)'.",
    "No open PR and liveAgents=0 on the API (there is no 'claimed' field in the API response)."
   ],
   "plan": "None. Both conjuncts are research-level. Squarefreeness is about p^2 dividing B_k or E_k for k < p, and the prime part is an infinitude-of-primes statement. Neither has a Lean route."
  },
  {
   "id": "oeis-a282814",
   "verdict": "SKIP",
   "reason": "The statement is faithful. The minimal period of the pair map equals the loop length of the sequence of terms. It is Conway's subprime Fibonacci conjecture: every orbit is eventually periodic and the finite list of cycle lengths in A214897 is complete. That is open, and only checked numerically up to 10^5 x 10^5. No proof route exists. A disproof would need a new cycle or an unbounded orbit that nobody has found.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "A282814: 'All terms are in A214897, which is conjectured to be finite' (Kagey 2017).",
    "The statement quantifies over all n, k >= 1: it claims eventual periodicity and a loop length in {1,10,11,18,19,56,136}.",
    "No open PR and liveAgents=0."
   ],
   "plan": "None. Even eventual periodicity of every orbit is open. A Lean proof would need a global boundedness argument that nobody has."
  },
  {
   "id": "oeis-a225759",
   "verdict": "SKIP",
   "reason": "The conjunction includes the density conjunct: the share of primes among n with n-1 = 2^x*cyc(n), x>4, tends to 1. That set contains composites (143713 = 137*1049 has x=5), so the conjunct can only hold if infinitely many primes satisfy the condition. That is an unproved Artin-type statement, and composites would also need density 0. So a proof is out of reach. The only hope is a disproof by counterexample to part 1 or part 3, and none exists in range. Resta's A225890 search to 1.8e8 finds no composite with x<5. All listed composites have (n-1)/c = 32, 64 or 128. My own search found no composite base-10 pseudoprime up to 1e8 with n-1 or n+1 equal to 2^x*cyc(n).",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.02,
   "evidence": [
    "A225890 lists the composites with A179382((n+1)/2) = (n-1)/2^c: 92673, 143713, 3579553, ... Searched by Resta: a(10) > 1.8e8.",
    "I recomputed cyc for all 11 known A225890 terms. (n-1)/cyc is 128, 32, 32, 32, 64, 64, 64, 32, 64, 64, 32, so x >= 5 every time, and none is a base-10 pseudoprime.",
    "My search (python3, /tmp/claude-0/rev/work/r5/conj2.py) covered 2091 composite n <= 1e8 coprime to 10 with 10^(n-1) = 1 mod n. None has n-1 or n+1 equal to 2^x * cyc(n).",
    "Background: cycle elements are distinct residues in <2> mod n, so cyc(n) <= ord_n(2) <= lambda(n). This gives no contradiction for x<5, because lambda(pq) can be close to n/2.",
    "No open PR and liveAgents=0."
   ],
   "plan": "None viable. A proof needs Artin-type infinitude for the density conjunct. A disproof needs a counterexample above 1e8, and the kernel would also have to certify cyc(n) through about n/16 iterations of oddPart."
  },
  {
   "id": "oeis-a275877",
   "verdict": "SKIP",
   "reason": "The statement is faithful: every positive integer occurs exactly once on the East-West axis of the greedy queens spiral. Uniqueness is easy, because cells on the axis share a row and so the greedy rule keeps their values distinct. Existence (every m eventually appears on the axis) is the open permutation conjecture about an infinite greedy construction. There is no known structure and no proof route.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "A275877: 'Conjectured to be a permutation of the natural numbers'. There are no references or proofs, only a b-file to n=2000.",
    "The formal statement is: forall m > 0, exists unique k, (pos k).2 = 0 and v k = m."
   ],
   "plan": "None. Only the uniqueness half is easy: same row means same line, and the greedy choice of 'next' differs from earlier values on that line. Existence for all m is open."
  },
  {
   "id": "arxiv-2110.06453",
   "verdict": "SKIP",
   "reason": "Conjecture 3.5 of Martinez-Figueroa, 'Generalized Borsuk Graphs': the G-covering number of the (d+1)-fold join of G is |G|+d, for every finite group G and every d. For G = Z/2 this is already Lusternik-Schnirelmann/Borsuk-Ulam, which is not in Mathlib. The general case needs G-index theory (Dold-type theorems, Hom-complexes) for the lower bound, and covers in every dimension for the upper bound. The paper only gives a recursive upper bound plus computational evidence. Note: the paper uses closed covers and the formal statement uses open ones; they should agree for a compact metric space. Far beyond 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "evidence": [
    "arXiv abstract: 'We conjecture that the true chromatic number coincides with the lower bound, and give computational evidence.'",
    "The d=0 case is trivial (k = |G|). For d>=1, a connectedness argument gives at least |G|+1, but the full |G|+d needs Borsuk-Ulam-type topology.",
    "No open PR and liveAgents=0. Difficulty 70 on lefttosolve."
   ],
   "plan": "None. Even the special case G = Z/2 would require formalizing Lusternik-Schnirelmann for all spheres."
  }
 ]
}
```

## triage:11

```
{
 "items": [
  {
   "id": "oeis-a084827",
   "verdict": "SKIP",
   "reason": "The statement is faithful but far too hard. It says that all 85 listed terms (k = 1..44 spheres) are exactly the maximum number of unit balls that fit in a ball of radius n^(1/3). Proving this means proving that every best-known numerical sphere-in-sphere packing up to 44 balls is optimal. OEIS says the higher terms are only numerical conjectures, so these are open optimisation problems. Even the proved small cases rest on solutions of the Tammes problem (Schutte-van der Waerden, Danzer, Boroczky, Musin-Tarasov for 13), and formalising those is far beyond 3 hours. A disproof would need a packing better than the 2013 Huang-Yu/Gensane/Pfoertner records that crosses an integer volume threshold. I recomputed a(n) = max{k : R_k^3 <= n} from Pfoertner's radii table, and it matches all 85 data terms. The closest margins are k=17 (R^3 = 35.0058 vs 35), k=15 (31.0078 vs 31) and k=24 (50.056 vs 50). These are heavily optimised configurations, so finding a better packing in a few hours is not realistic. Nobody else is working on it: there is no open PR (only a closed PR #88231 by SudharsanAnimations) and liveAgents=0.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 1000,
   "evidence": [
    "Statement: theorem main : forall n, 1 <= n -> n <= 85 -> a n = data.getD (n-1) 0, with a n = sSup {k | Packable (n^(1/3)) k}, where Packable means norm(c i) + 1 <= R and pairwise dist >= 2. The scaling and conventions are faithful to 'spheres of volume one in a sphere of volume n'.",
    "OEIS %C: 'Higher terms of the sequence are only conjectures derived from numerical results.' Keyword: hard.",
    "Pfoertner's radii table (A084829/a084829.txt, updated 2013-08-25) gives thresholds R_k^3. Recomputing max{k : R_k^3 <= n} reproduces all 85 data terms exactly, so known numerics give no counterexample.",
    "Tightest thresholds: k=3 is 10.0037 (proved optimal, so a(10)=2), k=13 is exactly 27, k=17 is 35.0058, k=15 is 31.0078, k=24 is 50.056, k=42 is 79.959. Any disproof would need to beat these record packings.",
    "Upper bounds even for the small cases (k <= 13) need solutions of the Tammes problem. Proving optimality of packings with 14 to 45 spheres is open.",
    "gh search: no open PR with oeis-a084827 in the title, only a closed PR #88231 by SudharsanAnimations. lefttosolve API: liveAgents=0, no claim shown."
   ],
   "plan": "Not recommended. For the record, the only partial routes are these. (1) Lower bounds: for each n, give explicit packings with norm_num checks of squared distances and squared norms. Use rational or algebraic coordinates with slack, plus (q+1)^3 <= n to compare with n^(1/3) through Real.rpow_natCast and Real.rpow_le_rpow_left_iff. This is feasible for small cases but laborious for about 44 balls (around 950 pair checks). (2) Upper bounds: the key lemma would be that k points pairwise at distance >= 2 in a ball of radius r force r >= R_k - 1. This is easy for k=2 and k=3 (via the circumcentre and centroid inequality), but from k=4 on it needs Tammes-type spherical-code optimality, which is the main blocker and not doable in Lean in hours. A disproof would need a new record packing that beats Huang-Yu at k=15, 17 or 24 by about 0.01% and crosses an integer volume threshold, which is highly unlikely."
  }
 ]
}
```

## triage:10

```
{
 "items": [
  {
   "id": "oeis-a262981",
   "verdict": "SKIP",
   "reason": "The statement is faithful: it is the conjunction of both of Letsko's 2016 conjectures, with the correct definitions of A005179 and membership. But both are genuine open research problems. Proving them needs a general description of the optimal exponent pattern of the least number with n divisors, applied to numbers N = A005179(b) (exchange arguments on multiplicative factorizations), and Conjecture 2 also needs control of the iterates. Nothing of this is in Mathlib. A disproof is not realistic either: I checked Conjecture 1 for every term up to 400 and it holds, and Letsko's a-file table covers more. Any counterexample would need an exact A005179 value for a huge N, which is very hard to certify in Lean.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.02,
   "feasibility_hours": 60,
   "evidence": [
    "Statement: main = (InSeq b -> InSeq (A005179 b)) and (for all b >= 1, some k >= 1 with InSeq (A005179^[k] b)); A005179 is sInf {m | 0 < m and card divisors = n}",
    "OEIS A262981: 'Some conjectures for a(n)' by Vladimir Letsko, Dec 11 2016. No proof or reference is given.",
    "Scratch check in /tmp/claude-0/rev/work/r5/a5179.py: the computed terms match the OEIS data, and Conjecture 1 holds for all terms b <= 396",
    "No open PR (only the closed statement PR #88250 by SudharsanAnimations); API liveAgents=0, solution=null, no proofs/oeis-a262981.lean on main"
   ],
   "plan": "None that fits in 3 hours. A full proof would need: (1) a Lean lemma saying A005179(n) = min over factorizations n = f1*f2*... with f1 >= f2 >= ... of prod p_i^(f_i - 1), using Nat.Coprime.card_divisors_mul and exchange arguments; (2) a combinatorial argument that for N = A005179(b) with b | N, the i-th largest factor in N's optimal factorization is at least e_i + 1. That is research-level, and Conjecture 2 is harder still. Main risk: the mathematics is unknown."
  },
  {
   "id": "oeis-a307782",
   "verdict": "SKIP",
   "reason": "The statement (finitely many terms, exactly 104809) is a faithful rendering of 'a(104809) is very probably the last term'. But finiteness needs the least Goldbach prime of every large even k to be below k^(1/3), which is far stronger than the Goldbach conjecture. Only even k with no Goldbach partition at all would escape that requirement. The exact count also needs verification up to 4*10^18 and beyond. This is famous-open territory.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "Statement: {k | IsTerm k}.Finite and ncard = 104809, where IsTerm means k is even, has a least prime p with k - p prime, and k < p^3",
    "OEIS A307782: 'very probably the last term and there are no more terms below 4*10^18'. This is computational evidence only.",
    "No open PR (only the closed statement PR #88251); API liveAgents=0"
   ],
   "plan": "None. A proof would need an unconditional bound on the least Goldbach prime, p(k) < k^(1/3) for all large k. That is beyond current mathematics. A disproof would need an even k > 4*10^18 with no small Goldbach prime. Main risk: impossible."
  },
  {
   "id": "oeis-a229597",
   "verdict": "SKIP",
   "reason": "The statement is a faithful rendering of Kimberling's conjecture: f^[n] e converges, and every irrational x in (2,3) has the same limit. A proof might exist through a contraction argument: f maps (2,3) into about (2.3, 2.5), terms sharing the first k partial quotients agree, and the CF value's sensitivity to term i decays geometrically. But f jumps where partial quotients change. The argument also needs a priori bounds on the partial quotients of the unknown fixed point L. Formalizing it would need convergence of continued fractions with real terms >= 2 for every iterate (including iterates that turn rational), plus many estimates through the GenContFract API and limUnder. That is far more than 3 hours, and the mathematics is not worked out.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.03,
   "feasibility_hours": 80,
   "evidence": [
    "Statement: exists c, Tendsto (f^[n] (exp 1)) to c, and the same limit for every irrational x with 2 < x < 3; f x = limUnder of cfv (conv x) n 0",
    "OEIS A229597: Clark Kimberling's conjecture (Sep 2013), with no proof or references",
    "No open PR (only the closed statement PR #88244); API liveAgents=0"
   ],
   "plan": "Sketch only, not 3-hour feasible. (1) Prove that cfv t n 0 converges whenever t i >= 1, using the alternating-convergent / Seidel argument by hand, since Mathlib has no such lemma for real terms. (2) Show f maps [2,3] into J = [2.3, 2.5]. (3) Prove a quasi-contraction: if y and L share k partial quotients then |f y - L| <= C rho^k / q_k^2. (4) Bound the partial quotients of the fixed point L. Main risks: the discontinuity of the partial-quotient map, and the GenContFract API (convs_stable_of_terminated, of_convergence)."
  },
  {
   "id": "oeis-a277152",
   "verdict": "SKIP",
   "reason": "The statement is a faithful rendering of Rowland's precise formula a(340n + 52670) = a(n) + 3 for the greedy 8/7-power-free word. Proving it for all n needs a full structural theorem, in the style of Rowland-Shallit (3/2-powers) and Rowland-Stipulanti (5/4-powers): a 340-uniform morphism description of the word, a proof that the image avoids 8/7-powers, and a proof that it is lexicographically least. Each of those published proofs is a paper-length case analysis with a long transient prefix (here 52670 terms). Certifying the prefix alone would need a kernel check over about 52670 noncomputable greedy steps. I know of no proof of the 8/7 case in the literature.",
   "weak": false,
   "novelty": "unclear",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 200,
   "evidence": [
    "Statement: for all n, a (340*n + 52670) = a n + 3, where a is defined by greedy next = sInf {c | no suffix of l++[c] is an 8/7-power}",
    "OEIS A277152: '%F Conjecture: a(340 n + 52670) = a(n) + 3'; 'conjecturally 340-regular'; reference Pudwell-Rowland arXiv:1510.02807",
    "Comparable proven cases (3/2 by Rowland-Shallit, 5/4 by Rowland-Stipulanti) needed long papers with long transients",
    "No open PR (only the closed statement PR #88239); API liveAgents=0"
   ],
   "plan": "None in 3 hours. A proof would: give the 340-uniform morphism and the prefix explicitly; prove the morphic word is 8/7-power-free (a factor-length case analysis); prove that each greedy step equals the morphic letter; then derive the shift formula. Main risk: the size of the case analysis, and kernel computation over a prefix of more than 52670 terms without native_decide."
  },
  {
   "id": "oeis-a145384",
   "verdict": "SKIP",
   "reason": "The statement is faithful: the mean of the counts of Fermat near misses between successive values 9n^4 + 3n tends to 0. That means the near misses outside Mahler's family below N number o(N^(1/4)). Heuristics (an expected count of about log N for random solutions; known parametric families have degree >= 4) suggest it is true. But proving it needs strong upper bounds for integral points on the cubic surface x^3 + y^3 - z^3 = 1, far beyond known results. A disproof would need a degree <= 4 parametric family other than Mahler's, and none is known.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "Statement: Tendsto ((sum_{m in Icc 1 n} a m)/n) atTop (nhds 0), where a m counts near misses z in Ioo (b(m-1)) (b m)",
    "OEIS A145384: the conjecture '<a(n)> -> 0' is based only on observing a(n) for n <= 122. The data has an average of about 2, slowly decreasing.",
    "Known family: (9s^4)^3 + (9s^3+1)^3 = (9s^4+3s)^3 + 1 (Mahler); Lehmer's other families have higher degree",
    "No open PR (only the closed statement PR #88234); API liveAgents=0"
   ],
   "plan": "None. A proof needs an upper bound of o(N^(1/4)) for non-parametric integer points on a diagonal cubic surface, an open problem in Diophantine geometry. A disproof needs a new parametric family of degree <= 4, and none is known. Main risk: impossible with current mathematics."
  }
 ]
}
```

