# Workflow wf_bed7ef8e-d37: agent results

## triage:0

```
{
 "candidates": [
  {
   "id": "aist-alon-random-permutation-universality",
   "verdict": "open",
   "confidence": 0.003,
   "plan": "Unsolved: raw=404, sol=None, and both PRs (#63027, #26132) are closed. The statement faithfully formalizes Alon's conjecture: pattern containment via a StrictMono f with order-isomorphic values, k-universality, length = ceil((1+eps)k^2/4), and probability = ncard/n! tending to 1 for each eps>0. I found no misformalization. Any proof needs sharp concentration of the longest increasing subsequence (around 2 sqrt n, Baik-Deift-Johansson level) plus a universality argument beyond He-Kwan's O(k^2 log log k). A disproof (the header cites Ever-Hadani's claim that 1/4 is not attained) needs equally deep probabilistic asymptotics. Neither fits in 2 hours."
  },
  {
   "id": "arxiv-1905.08210",
   "verdict": "open",
   "confidence": 0.003,
   "plan": "Unsolved: raw=404, sol=None, and PR #63114 is closed. This is Sidorenko's Conjecture 1.2 (Electron. J. Combin. 2021): t(G,g) >= ||g||^{e(G)} for every graph G and every doubly nonnegative kernel g. The formalization is faithful. Volume on unitInterval is a probability measure. NonnegSpectrum is a genuine PSD condition, because bounded g and an L^2 f on [0,1] make g f f integrable, so the junk value 0 never applies. The n=0 case is 1 <= 1. The paper proves only special classes (complete graphs, unicyclic, bicyclic, <=5 vertices). The general case covers all graphs, including Sidorenko-type bipartite cases for PSD kernels, so it is a genuine open problem. A counterexample, if one exists, would need a step-function kernel plus heavy Lean measure-theory computation over Fin n -> unitInterval. Out of reach."
  },
  {
   "id": "arxiv-2103.13542",
   "verdict": "open",
   "confidence": 0.001,
   "plan": "Unsolved: raw=404, sol=None, and PR #62633 is closed. This is Sahay's Conjecture 1.1, the 2k-th moment asymptotic of Hurwitz zeta on the critical line for every rational alpha in (0,1] and every real k>0. With alpha=1 it contains the full Keating-Snaith moment conjecture for the Riemann zeta function (open for every k other than 1 and 2). The definitions (rpow of the norm, the interval integral from T to 2T, IsEquivalent atTop, c>0) are faithful and the header argues so carefully. I found no misformalization. Famous-level open problem; not feasible."
  },
  {
   "id": "arxiv-2112.01385",
   "verdict": "skip",
   "confidence": 0.003,
   "plan": "Unsolved: raw=404, sol=None, and PR #62684 is closed. This is a proved theorem, not an open problem: Bucic-Cooper-Kral-Mohr-Munha Correia, uniform Turan density of tight 3-uniform cycles of length l>=5 is 4/27 if 3 does not divide l, and 0 otherwise. The formal 'AttainableDensity' (exact p*C(|U|,3) for every |U|>=eps*n, with no error term) differs from the usual (d,eps)-dense notion, but has the same supremum: the formal notion implies the standard one with eps'~eps^3, and the standard constructions give every p<d formally. So the statement is faithful and true. The 3|l case alone needs Erdos's theorem that dense 3-graphs contain K(t,t,t) (supersaturation / iterated Cauchy-Schwarz), with each tight-cycle vertex i sent to part i mod 3. The 4/27 case needs the random-tournament construction with a concentration bound over all linear-size subsets, plus the paper's deep embedding upper bound. Far beyond 2 hours."
  },
  {
   "id": "arxiv-2201.08767",
   "verdict": "open",
   "confidence": 0.005,
   "plan": "Unsolved: raw=404, sol=None, and PR #62819 is closed. I checked the paper's text: this is exactly Day-Lo Conjecture 1.5. Every k-edge-colouring of K_{V,W} has a one-way infinite monochromatic path of upper density >= 1/k, where V and W are infinite, disjoint and partition the positive integers. The formalization is faithful. path : N embeds into N with alternating V-W edges of one colour, and the Real limsup of the bounded ratio is the genuine upper density. The paper proves only k=1 (trivial) and k=2, and gives 1/(2k-3) for k>=3. The authors call the k>=3 case a natural open problem, and Proposition 1.4 shows 1/k would be sharp, so it is not a sloppy bound. No small-case counterexample exists. Research-level infinite Ramsey argument; out of reach."
  },
  {
   "id": "arxiv-2210.06768",
   "verdict": "open",
   "confidence": 0.0005,
   "plan": "Unsolved: raw=404, sol=None, and PR #62530 is closed. This is irrationality of the Euler-Gompertz constant delta = integral over (0,inf) of e^{-t}/(t+1), about 0.5963. The definition is correct. This is a famous open problem, comparable to the irrationality of the Euler-Mascheroni constant. Only results such as 'at least one of gamma, delta is transcendental' (Rivoal) are known. No hope."
  },
  {
   "id": "arxiv-2104.11006",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: open PR #63130 by marcusbuffett. Side note: the statement looks false as formalized. Take t=k, so J=univ and every fiber is a singleton. Then feasible x just means x w = l for all w, every permutation of words preserves feasibility, and lpGroup is all of Perm(Word k s), of order (s^k)!. Wreath k s has order (s!)^k k!. Witness: k=2, s=3, t=2, l=1 gives 9! versus 72, so they are not isomorphic. The open PR is likely this disproof."
  },
  {
   "id": "arxiv-2305.12269",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: open PR #71150 by alireza-karimi. Otherwise it would be a hard open harmonic-analysis estimate (the endpoint L^1 x L^q bound for a bilinear lacunary spherical maximal function), out of reach anyway."
  },
  {
   "id": "arxiv-2410.17681",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: open PR #62987 by marcusbuffett (the statement asserts that Conjecture 1 is false, so that PR is presumably a numerical disproof built on the Bessel J0 zeros)."
  }
 ]
}
```

## triage:1

```
{
 "candidates": [
  {
   "id": "arxiv-2505.17325",
   "verdict": "skip",
   "confidence": 0.02,
   "plan": "Unsolved (raw=404, sol=None, only a closed PR). I checked the formalization by hand: in SymmetricAllowed, each of the 6 orderings of an edge matches the right (colour, orientation flag) pattern, and the reversed HasHom (h z, h y, h x) is correct. The easy direction (a hypergraph exists, so no hom) holds: build a Q-colouring from all P_i-colourings using order_q and flags. The degenerate cases s=0 and an empty palette are consistent. So the statement looks faithful and true. The hard direction (no hom in either orientation, so a separating hypergraph exists) needs the paper's construction: a random or universal P-coloured hypergraph plus ordered hypergraph Ramsey or compactness to pull out a hom. That is thousands of lines of Lean and far beyond 2 hours. No small disproof witness is possible because the statement appears correct."
  },
  {
   "id": "arxiv-2507.16399",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR #65298 by my-other-github-account (not cole-dexter). Skip."
  },
  {
   "id": "arxiv-2510.04604",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR #63792 by marcusbuffett. Skip."
  },
  {
   "id": "arxiv-2602.08286",
   "verdict": "open",
   "confidence": 0,
   "plan": "Unsolved, but this is Sun's 2015 conjecture (every n>1 is x+y with x+ny and x^2+ny^2 both prime), which is Goldbach-strength. A Python check of the exact Lean statement (x,y>0, n=x+y) found no counterexample for 2<=n<=20000, so a disproof is not available either. Out of reach."
  },
  {
   "id": "arxiv-2602.24239",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR #62984 by marcusbuffett. Skip."
  },
  {
   "id": "arxiv-2609.27836",
   "verdict": "skip",
   "confidence": 0.01,
   "plan": "Unsolved (only a closed PR). The easy parts are fine. upperBound(m-2) <= 1/(m+2) follows by induction, since (m+1)(m+3) <= (m+2)^2. The numbers behave as stated: 1/u_{m-2} - m - log m tends to about 0.768 by m = 10^7, so it is bounded. baseGap for m=2 equals p+q. The core claims are research-level: GLB >= 1/(1080 m) for all reversible chains and all n, a matching construction with ratio <= u_{m-2}, and the exact IsGLB = 1/4 for m=2. I checked numerically against the exact definitions with an exact DP on (w0, last state, count): the m=2 ratio n*projGap/baseGap falls slowly with n (0.69 at n=10, 0.34 at n=320, as p goes to 0) and never drops below 1/4, so no disproof. I also ruled out junk values: zero energy with positive variance is impossible because the window chain is irreducible, the all-constant-occupation periodic case gives projectedGap=1 and a large ratio, and baseGap > 0. Out of reach."
  },
  {
   "id": "erdos-558",
   "verdict": "skip",
   "confidence": 0.01,
   "plan": "Unsolved (only a closed PR). The formalization looks faithful: R 0 = 1 only affects small k; t=1 gives stars with Theta(k); s >= (t-1)!+1 implies s >= t, so the KST-based upper bound is O(k^t). The required results are R_k(K_{2,2}) ~ k^2 (polarity graphs plus primes close to k, roughly p_{n+1}/p_n -> 1, a PNT-type input I don't expect Mathlib to have), R_k(K_{3,3}) ~ k^3 (Alon-Ronyai-Szabo norm graphs over finite fields), and Theta(k^t) via projective norm graphs. Each is a major formalization effort, far beyond 2 hours."
  },
  {
   "id": "mo-100816",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unsolved (only a closed PR). This is the genuinely open conjecture that |A n| = omega(k^n) for every k, i.e. the number of distinct spanning-tree counts of connected graphs on n vertices beats every exponential. As far as I recall, the best constructions (Stong; Chan-Kontorovich-Pak via continued fractions and Zaremba) give only exp(c n / (log log n)^{2/3})-type lower bounds, which is subexponential, against the trivial upper bound n^(n-2). The formalization looks faithful: A 0 is empty since Connected needs Nonempty, and each A n is finite. No route in 2 hours."
  },
  {
   "id": "mo-130367",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR #63083 by marcusbuffett. Skip."
  },
  {
   "id": "mo-153865",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PRs #71515 (marcusbuffett) and #71102 (SulkBash). Skip."
  }
 ]
}
```

## triage:3

```
{
 "candidates": [
  {
   "id": "mo-405096",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh: raw=404, sol=None, but OPEN PR #63035 by marcusbuffett (another user). Skipped per rule."
  },
  {
   "id": "mo-413935",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "No other user has an open PR (only closed #62592 by max-otc, which is probably the statement merge). The formalization matches the MathOverflow question. I brute-forced the exact definitions: f(0..6) = 0,0,1,3,4,4,5, so nothing degenerate (sInf over a nonempty range, natAbs, Bool signs all behave). The claim is that lim n^(-3/2) min_a max_x |sum_{i<j} a_ij x_i x_j| exists. Only f(n) = Theta(n^(3/2)) is known: the lower bound comes from the second moment, E_x[val^2] = n(n-1)/2, plus a hypercontractivity/Erdos-type argument, and the upper bound from random a plus a union bound. Existence of the limit is open, and there is no Fekete-type sub/superadditivity for min-max at the n^(3/2) scale. Out of reach."
  },
  {
   "id": "mo-47656",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PRs #71774 (artnoage) and #71667 (alireza-karimi) by other users. Skipped."
  },
  {
   "id": "mo-478591",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR #63053 by marcusbuffett. Skipped."
  },
  {
   "id": "mo-480354",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR #63015 by marcusbuffett. Skipped."
  },
  {
   "id": "mo-490379",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PRs #63727 (marcusbuffett) and #64006 (Genbox). Skipped."
  },
  {
   "id": "mo-490545",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Already solved: raw=200, and the site solution is by zarnab222-dev (PR #62478, proof)."
  },
  {
   "id": "mo-96121",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR #63154 by marcusbuffett. Skipped."
  },
  {
   "id": "oeis-a001083",
   "verdict": "open",
   "confidence": 0.005,
   "plan": "No other user has an open PR (only closed #62600 by usjpin). The formalization checks out. IsKolakoski pins down A000002 (exists and is unique, so the statement is not vacuous). The recursion a(n) = S(a(n-1)) reproduces the data 1,2,2,3,5,7,10,15,23,34,50,75,113,170,255, verified in Python from the exact definitions up to 10^7 terms. a(n)/(3/2)^n is about 0.58196 for n = 34..42. Because a(n)/a(n-1) = 1 + (fraction of 2s in the first a(n-1) Kolakoski terms), the claim implies the Kolakoski density 1/2 (Keane's famous open problem) along this subsequence, plus a summable error rate and a pinned constant in [0.5819, 0.5820]. A finite computation cannot disprove it either. Out of reach."
  },
  {
   "id": "oeis-a030112",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR #71052 by rleshner. Skipped."
  }
 ]
}
```

## triage:2

```
{
 "candidates": [
  {
   "id": "mo-176635",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: chk.sh shows OPEN PRs #71539 (marcusbuffett) and #71436 (alireza-karimi). raw=404 and sol=None, but other people's open PRs disqualify it."
  },
  {
   "id": "mo-19726",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Already solved: raw=200, and the site lists a solution by marcusbuffett (proof, PR #63124)."
  },
  {
   "id": "mo-260618",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #63059 by marcusbuffett. #63049 is closed and is probably the statement PR."
  },
  {
   "id": "mo-27633",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #71330 by alireza-karimi. #62223 by max-otc is closed and is probably the statement PR."
  },
  {
   "id": "mo-289174",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #63096 by marcusbuffett."
  },
  {
   "id": "mo-302028",
   "verdict": "open",
   "confidence": 0.02,
   "plan": "Not taken (raw=404, sol=None, only closed PR #63021 by max-otc). The formalization matches the MO statement: n product factors give the (1+X)^n denominator, and n-k is fine because k <= n. For n=0, num=1 and P=1. I checked the exact Lean num with sympy for n=0..12: num(n) is divisible by (1-X)^(2n)(1+X)^n every time, the quotient has all coefficients positive, and Q(1)=1,1,5,61,1385,... are the Euler numbers E_{2n}. So there is no disproof. Proving it for all n means proving a q-analogue identity for the Euler numbers plus coefficient positivity. That needs a combinatorial interpretation (for example a statistic on alternating permutations, or a q-continued fraction) for both the divisibility and the positivity, and the question is unanswered as far as I could tell (MO was not reachable from this session). Formalizing it in Lean/Mathlib in 2 hours is not realistic. Skip."
  },
  {
   "id": "mo-303334",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #63038 by JeremyDevs."
  },
  {
   "id": "mo-315041",
   "verdict": "open",
   "confidence": 0.03,
   "plan": "Not taken (raw=404, sol=None, only closed PR #62954 by max-otc). The formalization is faithful: Close uses Xᶜ in Finset (Fin n), n=0 gives card 4, and positivity only matters as an upper bound. The site text says a yes answer would settle the unsolved MO 308839, so this is a research-level discrepancy question. My search found no counterexample. (1) 0/1 case, with 0 replaced by a small epsilon: identical type pairs cancel, so each of the 15 nonzero types appears at most once. I checked all 2^15 type subsets against all signings and found no counterexample (scripts in /tmp/claude-0/work/triage/c315041.py and b315041.py). (2) General real entries: I ran an exact MILP (scipy HiGHS, big-M disjunctions over all 2^(n-1) signings) maximizing the margin delta. Every signing must have at least 2 coordinates with |sum| >= 1+delta. It is proven optimal at delta = 0 for n = 4, 6 and 8, and odd n is covered by appending a zero vector. So the claim holds for every n <= 8, and the bound is tight (equality configurations exist), so there is no slack for a cheap disproof. The easy part is the known 2-coordinate pairing lemma: sort by coordinate a, pair consecutive items, split each pair, and a-discrepancy <= a_max <= 1 whatever the orientation. It leaves sign choices on difference vectors in [-1,1]^3, where '2 of 3 within 1' can fail in general, so finishing needs a new idea. A Lean proof within 2 hours would need new mathematics. Skip unless someone finds a proof idea first."
  },
  {
   "id": "mo-317062",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #64455 by caa1982."
  },
  {
   "id": "mo-331202",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #63097 by marcusbuffett."
  }
 ]
}
```

## triage:5

```
{
 "candidates": [
  {
   "id": "oeis-a132129",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: chk.sh shows OPEN PR #64791 by SudharsanAnimations (raw=404, sol=None). For the record, the 'at most n-1 digits' half is easy: an n-digit pandigital has digit sum n(n-1)/2, so it is divisible by n-1 (n even) or by (n-1)/2 (n odd), and n=5 makes it even. The 'exactly n-1 digits' half needs an (n-1)-digit distinct-digit prime for every n, which is Schmidt's open conjecture."
  },
  {
   "id": "oeis-a156552",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #70097 by rleshner (raw=404, sol=None). Not analysed further."
  },
  {
   "id": "oeis-a163846",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "No PR is open (only the closed statement PR #62923). The formalization matches Sun's conjecture (OEIS comment, Feb 25 2013). Both directions are out of reach. Separation: for p = 2 mod 3, g(p) avoids 2p-3 (which is 1 mod 3) only if a smaller Goldbach-type pair q + (2p-q) = 2p with q in (p, 2p-3) always exists, which is Goldbach-strength and unproven. Connectivity: showing every prime in a class reaches every other along edges p -- g(p) of an infinite graph is a genuinely open graph conjecture. There is no cheap witness to disprove it either, since Sun checked it numerically."
  },
  {
   "id": "oeis-a185104",
   "verdict": "open",
   "confidence": 0.02,
   "plan": "No other open PR (only the closed statement PR #62957). The formalization is faithful: OEIS lists terms up to 3911 and Krizek conjectures the next terms are R19 and R23. My Python brute force over the exact swap definition found no counterexample for 2 to 10 digits: it reproduced 9 two-digit terms, 10 three-digit terms and only 3911 with four digits, and found zero terms with 5 to 10 digits. Heuristically the statement is almost surely true, so a disproof is not realistic. The easy parts: (a) digits must lie in {1,3,7,9}, since any digit can be swapped to the units place; (b) R19 and R23 are terms if prime, since every swap gives the same number, but proving them prime needs hand-built Lucas/Pratt certificates (lucas_primality plus a fuel-based modular exponentiation, because norm_num trial division up to 10^11 is infeasible); (c) composite R_k for k <= 23 have explicit factors. The hard part is excluding every non-repunit with 5 to 23 digits (up to 4^23 ~ 7e13 digit strings). A mod-7 argument handles 'all digits equal but one' when 6 does not divide L (the swaps move the odd digit to all residues 10^i mod 7). The general two- and three-digit-value patterns need a Cauchy-Davenport/Vosper-style residue case analysis over several primes (7, 13, 17, 19, 23, ...) plus large finite enumerations for L <= 10. That is research-level and far too heavy for the kernel without native_decide."
  },
  {
   "id": "oeis-a187762",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "No other open PR (only the closed statement PR #62283). The formalization is faithful (tailSum over Nat.nth Nat.Prime with 2n <= m). Existence for every n of a chain of 2n+1 consecutive primes whose odd tail sums are all prime is a Dickson/prime-pattern-type conjecture, and the OEIS entry itself says it may follow only from Dickson's conjecture. Known values grow fast (a(10) = 2803083484951). It is out of reach."
  },
  {
   "id": "oeis-a197170",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #69710 by Robertboy18 (raw=404, sol=None)."
  },
  {
   "id": "oeis-a215174",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #65592 by SudharsanAnimations (raw=404, sol=None). Part (1) would also need a uniquely represented p^2+q^2 with exactly n distinct prime factors for every n, which looks open in general."
  },
  {
   "id": "oeis-a216468",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "No other open PR (only the closed statement PR #62209). The formalization matches OEIS: p prime, with some d > 0 such that p-kd is prime for k = 1..6, and truncated subtraction is harmless. The statement needs every prime above 198702899 to be the top of a 7-term arithmetic progression of primes (d a multiple of 210 for large p). That is a Green-Tao/Hardy-Littlewood-strength claim for every p and is unproven. Even the finite part (exactly 312722 missing primes up to 198702899) would need certifying about 3e5 non-memberships, each over all d, which is impossible in the kernel without native_decide. A disproof would also need a missing prime above 198702899, which is unknown and heuristically absent."
  },
  {
   "id": "oeis-a220749",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #70726 by kaceymon (raw=404, sol=None)."
  },
  {
   "id": "oeis-a223881",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: OPEN PR #66376 by caa1982 (raw=404, sol=None). For the record, it looks provable: prime(m-1)+1 < m^2 has at most one prime factor > m, and for large m every prime power r^k dividing it with r <= m divides m!, so the denominator is 1 or a single prime. Someone else holds it."
  }
 ]
}
```

## triage:4

```
{
 "candidates": [
  {
   "id": "oeis-a047704",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh: open PR #17951 by jagraj28 (TAKEN_BY_OPEN_PR). Skip. On the merits it is also out of reach: finiteness of the integers needing five positive cubes is a famous open Waring-type problem."
  },
  {
   "id": "oeis-a065204",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unsolved (raw=404, sol=None, only the closed statement PR #62727). This is the Lagrange-Rains-Sloane EKG conjecture that the first EKG term with n distinct prime factors is the primorial. It is genuinely open and would need a fine structural understanding of the EKG permutation. I checked the exact Lean definition with Python over 300000 EKG terms: the first terms with omega = 1..6 are 2, 6, 30, 210, 2310, 30030, all primorials, so there is no misformalization or small counterexample to exploit. Out of reach."
  },
  {
   "id": "oeis-a077128",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh: open PR #72366 by alireza-karimi (TAKEN_BY_OPEN_PR). Skip. For the record, the statement is true and provable, not open. By induction a(n) > T(n). Any prime above max(T(n), a(n-1)) is admissible. A composite admissible k has no prime factor <= n (a block of n consecutive integers holds a multiple of every such prime), so k >= (n+1)^2. It is therefore enough to show a(n) < (n+1)^2. Induction gives a(n) <= the (n-1)-th prime above T(n), so the problem reduces to having at least n-1 primes in (T(n), n(n+1)]. That needs a Chebyshev-type count (generalize Mathlib's centralBinom_le_of_no_bertrand_prime to carry the product of the primes in (y,2y]) plus an explicit check for n <= ~80. Python found all terms prime up to n = 3000."
  },
  {
   "id": "oeis-a091137",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh: open PR #70517 by CydeWeys titled 'Disprove oeis-a091137' (TAKEN_BY_OPEN_PR). Skip. I independently confirmed that the formalized Irwin conjecture is FALSE. Using both fixed-point reversion and Lagrange inversion over exact rationals, the denominator of 23!*[x^23]G is 547454472117564211200000, while a(22) = 9306726025998591590400000. They differ by a factor of 17. Further failures occur at n = 29, 34, 38, 49, ... All n <= 21 match, which is exactly where the header's numerical check stopped. A disproof would need G constructed explicitly with subst G Li2 = X and its 23rd coefficient computed in Lean."
  },
  {
   "id": "oeis-a091457",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unsolved (only the closed statement PR #63013). The conjecture says every max-numerator expansion of 1 into n-1 unit fractions plus a remainder starts with Sylvester's sequence. Proving it for all n needs a full characterization of the extremal expansions (Curtiss-type, but for the numerator, which is badly behaved), so it is genuinely open. My Python brute force against the exact IsExpansion definition confirms the header for n = 4, 5, 6: unique extremal expansions (2,3,11;5/66), (2,3,11,25;59/1650), (2,3,7,121,127;4951/645414), all consistent with the statement. A counterexample at n >= 7 could not be certified in Lean anyway, because exhaustive search over denominators of size 10^12 and more is infeasible. Out of reach."
  },
  {
   "id": "oeis-a094189",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh: open PR #17831 by gblacher2 (TAKEN_BY_OPEN_PR). Skip. It is also an Oppermann-strength open problem about primes between n^2-n and n^2."
  },
  {
   "id": "oeis-a096969",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh: open PR #71307 by CydeWeys titled 'Disprove oeis-a096969' (TAKEN_BY_OPEN_PR). Skip. I independently confirmed it is disprovable: a(n) <= n^2*4^(n^2) <= 8^(n^2), by injecting each path into (start cell, direction codes). So logb_{n!} a(n) <= n^2 log 8 / log n! = O(n/log n). If the differences tended to c > 0.09, telescoping would give logb_{n!} a(n) >= 0.09(n-N), and with log n! >= n log n - n (Real.pow_div_factorial_le_exp) that is a contradiction once log n > 48. The true limit is 0. The listed terms give differences of about 0.08 to 0.12 for n <= 12, which explains the guess."
  },
  {
   "id": "oeis-a098926",
   "verdict": "open",
   "confidence": 0.02,
   "plan": "Unsolved (only the closed statement PR #62908). I computed a(n) for n <= 18 by bitmask DP over the exact Lean matrix M (1,0,0,0,2,12,90,556,5242,...) and the order-8 recurrence holds exactly for n = 0..10, so there is no small counterexample. A proof would need rook-theory/transfer-matrix closed forms for the staircase board, then a creative-telescoping certificate for an order-8, degree-7 recurrence, then a separate derivation of the third-order ODE. Kauers-Koutschan only guessed these, and none of that machinery is in Mathlib. A disproof is impossible since the recurrence is true numerically, and kernel evaluation of large permanents is infeasible anyway. Out of reach."
  },
  {
   "id": "oeis-a111671",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unsolved (only the closed statement PR #62798). Analysis: Good n p means p = mq + 1 with q prime and m^n < q. m = 1 and q = 2 are impossible, and odd q forces even m. So a(n) is the smaller of (a) the least safe prime 2q+1 with q > 2^n and (b) the least prime mq+1 with even m >= 4 and q > m^n, which is at least 4^(n+1). Part (1) therefore needs a Sophie Germain prime in roughly (2^n, 2*4^n) for every n, and part (2) needs Sophie Germain primes to be dense near 2^n. Both are well beyond known results (infinitude of Sophie Germain primes is open). The definition is faithful (a(1) = 7 checks out). Genuinely open."
  },
  {
   "id": "oeis-a120355",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh: open PR #65774 by SudharsanAnimations (TAKEN_BY_OPEN_PR). Skip."
  }
 ]
}
```

## triage:7

```
{
 "candidates": [
  {
   "id": "oeis-a253279",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (chk.sh: raw=404, sol=None, only the closed statement PR 63070 by max-otc). Even if it were free, it would be open: injectivity is easy (m not in L and m is not 3, 4 or 5), but surjectivity is Shevelev's permutation conjecture for a greedy spiral sequence. The formalization looks faithful: positions 2, 4, 6, 8, the only neighbours of the origin (value 1), are preset, so the sInf set is never forced empty."
  },
  {
   "id": "oeis-a257312",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR 65237 by SudharsanAnimations (TAKEN_BY_OPEN_PR). It is an EKG-like permutation-of-primes conjecture (open) in any case."
  },
  {
   "id": "oeis-a257313",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR 65244 by SudharsanAnimations (TAKEN_BY_OPEN_PR). It is an EKG-like permutation-of-primes conjecture (open) in any case."
  },
  {
   "id": "oeis-a257716",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Not taken (raw=404, sol=None, only the closed statement PR 62396, not in taken_prefixed). The formalization is faithful. A Python simulation of the exact Lean build/term (primeCounting parity, newest-first list, p+x+y prime) reproduces the OEIS data: A = 3,7,13,53,37,19,71,61,79,89,29,139,... and B = 5,11,31,17,23,67,41,59,73,47,103,.... 2 can never be chosen, because 2+odd+odd is even. In 3000 steps each the sets cover every odd prime below about 59000, so there is no witness against it. The only way it could be false is an sInf over an empty set, which cannot be exhibited. Proving it means showing that two greedy prime-sum sequences each run through their whole prime-index parity class. That needs control over primes of the form q+x+y for arbitrary later x, y, which is far beyond Mathlib and current number theory. This is a genuine open permutation conjecture."
  },
  {
   "id": "oeis-a257717",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Not taken (raw=404, sol=None, only the closed statement PR 62611). It is the same conjecture as oeis-a257716, formalized with Nat.count Nat.Prime parity: e=0 gives 5 and 11 (count 2 and 4), e=1 gives 3 and 7 (count 1 and 3), and the starting values are included through membership in build. This matches the simulation above: no missing small odd primes, and 2 is excluded because the sum would be even. The formalization is faithful, with no misformalization witness. Out of reach for the same reason: it is a greedy prime-sum permutation conjecture."
  },
  {
   "id": "oeis-a258326",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (chk.sh shows only the closed statement PR 62973). It would be open anyway: the identity between the prime second-difference recurrence and floor(p_n*p_{n+2}/p_{n+1}) for all n needs fine control of prime gaps."
  },
  {
   "id": "oeis-a259922",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR 62946 by SudharsanAnimations (TAKEN_BY_OPEN_PR). It is an eventual-positivity statement about prime sums (open, needs explicit equidistribution of 2-adic valuations of p-1 in short intervals) in any case."
  },
  {
   "id": "oeis-a266121",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (chk.sh shows only the closed statement PR 62876). It would be open anyway: Karttunen's permutation conjecture for a greedy fibbinary-product sequence."
  },
  {
   "id": "oeis-a266948",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR 65318 by SudharsanAnimations (TAKEN_BY_OPEN_PR). It is a Goldbach-plus-twin-prime strength statement (open) in any case."
  },
  {
   "id": "oeis-a272295",
   "verdict": "taken",
   "confidence": 0,
   "plan": "OPEN PR 69525 by TaifengYi (TAKEN_BY_OPEN_PR). It reduces to the Euler product prod_{p>=5} (1 + 4/(p+-1)^2) = 7/5, a numerical identity with no known closed-form reason."
  }
 ]
}
```

## triage:6

```
{
 "candidates": [
  {
   "id": "oeis-a227604",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PR 70874 by CydeWeys titled 'Disprove oeis-a227604'. Skip. Even if it were free, this is a Kotesovec asymptotic (IsEquivalent with n^-24 and a 7^(7n) growth rate), far beyond a 2-hour Lean effort unless the constant is simply wrong, and that disproof is apparently what PR 70874 claims."
  },
  {
   "id": "oeis-a229487",
   "verdict": "taken",
   "confidence": 0.05,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt, so the brief says skip it. chk.sh itself found no public claim: raw=404, sol=None, only the closed statement PR 62901, and liveAgents=0 on the site. If that listing is stale, this is the most reachable id in the batch. I computed the full inverse-totient tree for every listed prime with an exact recursive invphi, cross-checked against totient for x<3000. Every tree is finite and its max equals vals[i] for all 53 entries, so the statement is TRUE. The trees hold 931 nodes in total, the largest being 186 nodes for prime 241 (max 54582). Only 284 nodes are odd internal nodes (even y>=4 have no preimage because totient is even above 2: Nat.totient_even), and the largest m=y-1 is 27290. Proof plan: (1) Write a structural Bool/List enumerator gen ps m over candidate primes. Candidates are d+1 for d dividing m, filtered by trial division, and the enumerator returns early when m is odd and >1. (2) Prove completeness: if phi x = m, x>=1 and every prime factor of x is in ps, then x is in gen ps m. Do this by induction on ps, splitting x = p^a * r with Nat.ordProj_mul_ordCompl_eq_self, Nat.coprime_ordCompl, Nat.totient_mul and Nat.totient_prime_pow. Show every prime p dividing x is a candidate via Nat.totient_dvd_of_dvd (p-1 divides m). (3) Define T_i (computed in Lean by fuelled BFS or given as literals) and check by decide that gen(cands(y-1))(y-1) is a subset of T_i for every y in T_i, that 0 is in T_i when 1 is, and that max T_i = vals[i]. Python estimates about 20k gen calls and about 250k mod operations in total, so kernel cost looks fine. (4) A closure lemma: if f^[k] x is in T then x is in T, by induction on k with Function.iterate_succ_apply. (5) Get membership of vals[i] from explicit chains such as 138,45,25,21,13, with totients from a soundness lemma or Nat.totient_mul/totient_prime. Nat.nth Nat.Prime i for i<53 needs a Nat.nth evaluation lemma (e.g. Nat.nth_count with decide on Nat.count). I estimate 2 to 4 hours of engineering, about 0.3 to 0.4 success if pursued."
  },
  {
   "id": "oeis-a234359",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PR 65366 by SudharsanAnimations titled 'oeis-a234359'. Skip. Its first conjunct is Sun's prime-representation conjecture for every a>1 (Goldbach-strength) and cannot be proved."
  },
  {
   "id": "oeis-a238444",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (no open PR in the gh search). Mathematically open regardless. By Wilson's theorem the condition is i! = +-1 mod p, so i=1 and i=p-2 always count, and count p >= 2 for p >= 5. Getting count = 2 for infinitely many p means no other i in [2,p-3] has i! = +-1 mod p infinitely often. That is a heuristic Poisson-type statement with no known proof."
  },
  {
   "id": "oeis-a238506",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (no open PR in the gh search). Open regardless: it needs a prime among |P_i +- P_n/P_i| and |P_i/2 +- 2P_n/P_i| for every n>=2. That is primorial-prime-type, no structural trick makes one of the cases always prime, and the formalization looks faithful."
  },
  {
   "id": "oeis-a240821",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (no open PR in the gh search). Open regardless: this is Hofstadter's conjecture that the sequence is immortal iff n=2k or n=4k. I simulated the exact Lean recursion (index conditions f(i-k)<i and f(i-n)<i) for all 1<=k<=n<=60 with a cap of 200000 terms. The rows match the OEIS data (e.g. row 6 = 2349,24,0,28,54,41), and there is no mismatch with the conjecture, so no finite disproof is available. The 'only if' direction for all n is open."
  },
  {
   "id": "oeis-a241516",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "chk.sh: raw=404, sol=None, only closed PR 62818; not in the taken list. This is a Sun-type conjecture: every prime has a primitive root below p that is a partition number. I checked every prime below 20000 against the exact formal condition (orderOf in ZMod p = p-1, g < p) and found no counterexample (p=2 is handled by g=1). Proving it for all primes is out of reach (it is like Artin-conjecture statements restricted to a sparse set), and the formalization looks faithful."
  },
  {
   "id": "oeis-a241786",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "chk.sh: raw=404, sol=None, only closed PR 62215; not in the taken list. My Python mirror of nbev (factorial exponents via Legendre's formula) reproduces the OEIS data: a = 1,6,3,5,10,24,27,169,924,3168,720,3208,408 for n=0..12. So the formalization is faithful. The claim asks for every n to be realised by some (2k)!. Parity of v_p(N!) for odd p is the sum of i*d_i over the base-p digits d_i of N, mod 2. The required witnesses grow quickly (millions by n of about 24), and no constructive or CRT argument handles the digit-parity conditions in many bases at once. Genuinely open."
  },
  {
   "id": "oeis-a242514",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PR 71039 by rleshner titled 'oeis-a242514'. Skip."
  },
  {
   "id": "oeis-a251715",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PR 62816 by sobrien032 titled 'oeis-a251715'. Skip. It is also an equivalence involving the Yellowstone permutation property, which is a proved theorem (Applegate-Sloane-Zaleski) but very hard to formalize. Out of reach in 2 hours."
  }
 ]
}
```

## triage:8

```
{
 "candidates": [
  {
   "id": "oeis-a273216",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Already solved: raw=200 and the site credits sobrien032 (PR 62241). There is also an open PR by SudharsanAnimations, and the id is in taken_prefixed.txt."
  },
  {
   "id": "oeis-a274212",
   "verdict": "open",
   "confidence": 0,
   "plan": "Out of reach. Conjunct 1 says every even gap 2r appears infinitely often between consecutive products of lesser twin primes. That is at least as hard as twin-prime and prime-gap conjectures. Conjunct 2, the asymptotic term(n) ~ C n log^2 n with C > 1/5, needs the twin-prime asymptotic (Hardy-Littlewood). Heuristically C = 1/(2*C2*prod(1-1/p)^-1), roughly 0.25-0.3, so the conjecture is consistent and cannot be disproved unconditionally. I found no misformalization: term 1 = 1, all terms are odd, and the n-1 offset is handled correctly."
  },
  {
   "id": "oeis-a274242",
   "verdict": "taken",
   "confidence": 0,
   "plan": "The id is in /tmp/claude-0/taken_prefixed.txt, which the brief says to skip. Its only PR (63075, Alienchisel) is closed."
  },
  {
   "id": "oeis-a277640",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Numerically true: part (i) holds for p<40, n<40, and part (ii) holds for p<30, k<=3 with p^k<=3000. So it is not misformalized and not disprovable. A formal proof is still out of reach. Part (i) is a p-adic supercongruence T(pn) = T(n) mod p^2 n^2 for all n (Lucas-type plus higher-order arguments). Part (ii) needs B_{p-2}(1/3) mod p for every k, which means formalizing Sun-style Bernoulli-polynomial congruences plus a k-induction on (T(p^k)-T(p^(k-1)))/p^(2k). That is research-level and cannot be done in 2 hours."
  },
  {
   "id": "oeis-a278554",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Already solved: raw=200 and the site credits Squee451 (PR 63330)."
  },
  {
   "id": "oeis-a280406",
   "verdict": "taken",
   "confidence": 0,
   "plan": "The id is in /tmp/claude-0/taken_prefixed.txt, so skip per the brief. Its only PR (62972) is closed."
  },
  {
   "id": "oeis-a281196",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Two open competing PRs exist, 70977 by nijv and 64358 by Genbox, and the id is in taken_prefixed.txt."
  },
  {
   "id": "oeis-a284386",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Two open competing PRs exist, 71109 by NOELOO6 and 64776 by caa1982, and the id is in taken_prefixed.txt."
  },
  {
   "id": "oeis-a284791",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Two open competing PRs exist, 71112 by CydeWeys (Prove) and 71218 by parthag2211 (Prove)."
  },
  {
   "id": "oeis-a286297",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "This is Sloane's permutation conjecture for a greedy triangle that avoids repeats in rows, columns and both diagonals, so it is open. A Python implementation of the exact Lean model matches the OEIS data for the first 81 terms, so the formalization looks faithful. Injectivity on every line follows from the greedy rule (sInf membership with a finite list, Nat.sInf_mem). Surjectivity is the open part: each value must eventually appear in every column and every diagonal. Up to 400 rows, columns contain every value up to about 158 and d-diagonals up to about 81, with no structural gap. One curiosity: the s=0 diagonal (the leftmost cells (r,-r)) appears to satisfy V r (-r) = r, but that is only one conjunct out of infinitely many lines. Not achievable in 2 hours."
  }
 ]
}
```

## triage:10

```
{
 "candidates": [
  {
   "id": "oeis-a316993",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PR #72959 by Mapika. Skip. (It is also a greedy-sequence permutation conjecture, which is genuinely open.)"
  },
  {
   "id": "oeis-a316994",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unsolved: raw=404, sol=None, only a closed PR (the statement itself). The first conjunct, that the sequence is infinite, is easy. Once the list has two or more distinct positive terms, m = l.sum is unused because it exceeds every term, and digits 2 (2*S) = 0 :: digits 2 S, so it is an infix. Hence next is positive. The second conjunct, a permutation of the positive integers (Sigrist), is a genuinely open permutation conjecture for a greedy sequence. A Python check of the exact Lean definition gives 2,1,3,5,10,4,8,11,6,7,... and every k < 200 appears within 3001 terms, so there is no disproof witness. Not misformalized. Out of reach."
  },
  {
   "id": "oeis-a317474",
   "verdict": "open",
   "confidence": 0.005,
   "plan": "Unsolved: raw=404, sol=None, only a closed PR. The claim is that #{x < 10^n : sigma(x) = sigma(x+1)} divided by #{x < 10^n : phi(x) = phi(x+1)} tends to 1. Even whether either equation has infinitely many solutions is an open Erdos-type problem, so the ratio limit is far out of reach. n = 0 gives 0/0 = 0 in R, which only affects finitely many terms. Not misformalized."
  },
  {
   "id": "oeis-a318413",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unsolved: raw=404, sol=None, only a closed PR. This is Kotesovec's log-asymptotic for the coefficients of prod (1-x^m)^(-m*tau3(m)). The Dirichlet series is zeta(s-1)^3, with a triple pole at s = 2. A saddle-point heuristic gives log P(e^-t) ~ zeta(3)/2 * t^-2 * log^2(1/t), hence log a(n) ~ (3 zeta(3))^(1/3) log(n)^(2/3) n^(2/3) / 2, exactly as stated. So the statement is very likely true and faithfully formalized: a(n) > 0 over Q, the truncation at m <= n is harmless, and IsEquivalent is eventual. But a rigorous Meinardus/Tauberian argument with a higher-order pole in Lean/Mathlib is far beyond 2 hours."
  },
  {
   "id": "oeis-a320589",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PR #71113 'Prove oeis-a320589' by CydeWeys. Skip."
  },
  {
   "id": "oeis-a328745",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PR #71671 'Prove oeis-a328745' by CydeWeys. Skip."
  },
  {
   "id": "oeis-a329416",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt, so skipped per the brief. It is also an open permutation conjecture for a greedy sequence (Hasler)."
  },
  {
   "id": "oeis-a331544",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt, so skipped per the brief. The average run length of prime gaps tending to e is also an open prime-gap distribution statement."
  },
  {
   "id": "oeis-a331546",
   "verdict": "open",
   "confidence": 0.005,
   "plan": "Unsolved: raw=404, sol=None, only a closed PR. The claim is that the number of residues of k^(k+1)+(k+1)^k mod p equals (1-1/e)p + O(sqrt p), a random-mapping heuristic that needs deep exponential-sum or equidistribution input; no known proof. A Python check of the exact definition reproduces OEIS 1,3,5,6,7,9,11,15,15,17. The normalized error (c - (1-1/e)p)/sqrt(p) stays within about [-0.3, 0.85] for p up to 10007, so there is no disproof route. Not misformalized."
  },
  {
   "id": "oeis-a331912",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt, so skipped per the brief. The ratio-limit conjecture between two greedy sequences is also open."
  }
 ]
}
```

## triage:11

```
{
 "candidates": [
  {
   "id": "oeis-a332886",
   "verdict": "disprovable",
   "confidence": 0.9,
   "plan": "The statement is false at m = 1, and the witness is easy. For n >= 2, both 1 = p(0) and p(n) are partition numbers that divide p(n), and p(n) >= 2, so a(n) >= 2. That makes {n | a n = 1} a subset of {0,1}, which is finite. The OEIS comment says literally 'every positive integer occurs infinitely many times', and Lean copies that wording exactly. So the literal conjecture is false. The authors almost certainly meant m >= 2 (OEIS also gives a(n) = A332887(n) + 2), so the orchestrator may want to call this misformalized-by-source. Python check: the Lean definition reproduces 1,1,2,2,2,2,2,4. Only PR is closed PR 62694, which is the statement itself; raw=404, sol=None. Lean disproof: theorem OMA.disproof : not type_of% @OMA.S_oeis_a332886.main. intro h; apply h 1 le_rfl; apply (Set.finite_Iio 2).subset; intro n hn; by_contra hlt (so 2 <= n). (1) Show 1 < p n: unfold p, rw [Fintype.one_lt_card_iff], and use Nat.Partition.indiscrete n (parts {n}) and the partition with parts = 1 ::m {n-1}, written as an anonymous structure with parts_pos and parts_sum. parts_pos holds because n-1 > 0, and parts_sum is 1 + (n-1) = n by omega. They differ because congrArg (fun q => Multiset.card q.parts) gives 1 vs 2. (2) obtain the singleton v from Set.ncard_eq_one.mp hn. (3) Show 1 is in the set via k = 0: p 0 = 1 by Fintype.card_unique (Unique (Nat.Partition 0) instance) or decide, plus one_dvd. Show p n is in the set via k = n and dvd_refl. (4) Rewriting with hv gives 1 = v = p n, which contradicts 1 < p n by omega. No heavy computation needed."
  },
  {
   "id": "oeis-a333418",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Open PRs by others: 71093 (xor2k) and 71270 (CydeWeys, 'Prove oeis-a333418'). Also listed in taken_prefixed.txt."
  },
  {
   "id": "oeis-a335315",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (raw=404, sol=None, only closed PR 62869). The claim is also a permutation conjecture for a greedy sequence plus compositeness of every adjacent concatenation, which is open anyway."
  },
  {
   "id": "oeis-a338119",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "The Lean definitions were checked with numpy up to 3*10^7 and give exactly 124 terms, the last being 10839, so there is no disproof witness. Proving it means showing every n > 10839 with n mod 8 not 0 or 2 is x^2+y^2+z^2+w^2 with x+y+2z = 4^k. That is a Zhi-Wei Sun type four-square conjecture with a linear restriction: an infinite statement needing ternary quadratic form theory, with no known proof. Out of reach."
  },
  {
   "id": "oeis-a349954",
   "verdict": "taken",
   "confidence": 0,
   "plan": "raw=200: already solved by ivillar (PR 63230, 45 points). Also has open PR 70580 by CydeWeys."
  },
  {
   "id": "oeis-a351627",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "The Lean hcnSeq/IsHCN definitions reproduce the OEIS data: the first 40 ratios are all prime (2,2,3,2,2,5,3,7,...). The faithfully formalized claim is that ratios of consecutive terms of A133411 are always prime. That needs deep structure theory of highly composite numbers (Ramanujan-type exponent control) and is an open conjecture. No counterexample, no misformalization found."
  },
  {
   "id": "oeis-a354434",
   "verdict": "open",
   "confidence": 0.005,
   "plan": "Simulating the Lean definition (spiral cells, Moore adjacency, gcd rule) reproduces the first 75 OEIS terms exactly. The direction convention is a reflection, which does not matter. This is a permutation conjecture for a greedy spiral sequence: OEIS notes that primes 397, 419, ... are still missing after 10^6 terms. Genuinely open."
  },
  {
   "id": "oeis-a356567",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Open PR 63592 by SudharsanAnimations. Also listed in taken_prefixed.txt."
  },
  {
   "id": "oeis-a357579",
   "verdict": "open",
   "confidence": 0.005,
   "plan": "Simulating the Lean greedy definition (IsPow includes 0 and 1, terms kept newest first) reproduces the first 64 OEIS terms exactly. The claim that every non-power eventually appears is a permutation-type conjecture for a greedy sequence, and OEIS calls it unproved. Out of reach."
  },
  {
   "id": "oeis-a357678",
   "verdict": "open",
   "confidence": 0.005,
   "plan": "Main says 10^n + 1 is prime only for n = 0, 1, 2. One step is easy: n must be a power of 2, since an odd factor d > 1 of n gives 10^(n/d)+1 as a proper divisor. The rest says no generalized Fermat number 10^(2^k)+1 with k >= 2 is prime. That is a famous-type open problem with infinitely many cases, comparable to Fermat primes. Out of reach."
  }
 ]
}
```

## triage:9

```
{
 "candidates": [
  {
   "id": "oeis-a294392",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: chk.sh reports TAKEN_BY_OPEN_PR, an open PR #72044 by nijv with title oeis-a294392. It is also an asymptotic conjecture of Kotesovec type, log(a(n)/n!) ~ sqrt(n log n), and would be out of reach anyway."
  },
  {
   "id": "oeis-a301746",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Skipped because the id is in /tmp/claude-0/taken_prefixed.txt (raw=404, sol=None, only the closed statement PR #63137). It is also a Kotesovec asymptotic, log a(n) ~ sqrt(n) log(n)^(3/2)/(2 sqrt 6), for a product generating function. A proof would need saddle-point or Meinardus-type analysis, which is far out of reach."
  },
  {
   "id": "oeis-a301937",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Skipped because the id is in /tmp/claude-0/taken_prefixed.txt (raw=404, sol=None, only the closed statement PR #62930). Not analysed further."
  },
  {
   "id": "oeis-a302334",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Skipped because the id is in /tmp/claude-0/taken_prefixed.txt (raw=404, sol=None, only the closed statement PR #62865). Not analysed further."
  },
  {
   "id": "oeis-a307407",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Already solved: raw=200, and the site lists a disproof by caa1982 (PR #64085, 35 points)."
  },
  {
   "id": "oeis-a303769",
   "verdict": "open",
   "confidence": 0.04,
   "plan": "Unclaimed: raw=404, sol=None, only the closed statement PR #62532. The Lean definitions are faithful to OEIS: stepA matches Corneth's official definition, and stepB matches A303762. I checked in Python that a303769(n) = a048675(a303762(n)) holds for every n <= 300000, so there is no disproof in reach. The OEIS entry says the equivalence has been open since 2018. Reduction: map squarefree numbers to bitmasks. The up-steps (least x*p with p not dividing x, versus least x+2^j) then agree exactly given the same history. Removing one prime also agrees, because the largest x/p means the smallest p, which means the smallest j, which gives the largest x-2^j. So everything reduces to one invariant of A303762's history: whenever x has an unused divisor, the largest unused divisor is x/p for a single prime p. This needs two facts: (i) if every x/p is used then every divisor is used; (ii) every unused x/m with m composite has an unused x/p with p < m. Proving (i) and (ii) needs a full structural description of which divisors have been used at each time. The sequence is not a permutation (13 never appears), and the block boundaries are irregular (n = 1, 2, 4, 8, 15, 31, 50, 102, 157, ...). That is research-level combinatorics, followed by a Lean simultaneous induction over noncomputable List histories with sInf and max'. Very unlikely in 2 hours."
  },
  {
   "id": "oeis-a305440",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unclaimed: raw=404, sol=None. The formalization is faithful: j(j+1)/2 is an exact division, and truncating the product at j <= k is exact. With modular arithmetic up to k = 60000 I get exactly the 72 OEIS zeros, the last being 3957. The claim is that the coefficient of x^k in prod (1 - x^{T_j}) is nonzero for all k > 3957. That is a nonvanishing statement for the coefficients of an infinite q-series with no known closed form, so it is genuinely open. A disproof witness, if one exists, would lie beyond any range the kernel could verify."
  },
  {
   "id": "oeis-a307873",
   "verdict": "open",
   "confidence": 0.02,
   "plan": "Unclaimed: raw=404, sol=None. The statement is faithful: Nat.nth Nat.Prime (n-1) with n >= 1, k >= 1, and cat computed from the digit count d of p. The known -1 cases (2, 5, 101, 127, ...) come from covering congruences in k. The obstacle is that every covering prime q other than 3 sees 10^d mod q, so the residue class of p mod Q that works depends on d mod L. An infinite family therefore needs infinitely many primes in a fixed class mod Q whose digit count lies in a fixed class mod L, i.e. primes in arithmetic progressions inside [10^(d-1), 10^d). That needs PNT-for-APs-level input, which Mathlib lacks; Dirichlet's infinitude theorem alone does not suffice. I also found no algebraic (difference-of-squares) family that covers all k. Out of reach."
  },
  {
   "id": "oeis-a308691",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unclaimed: raw=404, sol=None. Faithful: a Python check of P(k) for k < 3000 gives record terms ending at ..., 184, 229, with record fraction 1/69. Proving that no k > 229 ever has a zero fraction below 1/69 needs a lower bound on the zero count of 2^k proportional to its length. That is Erdős-type digits-of-2^n territory (even the presence of a 0 digit is open), so out of reach."
  },
  {
   "id": "oeis-a309655",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unclaimed: raw=404, sol=None, only the closed statement PR #62204. Faithful: a n = 0 iff some m has F n m = S n, and the checks a(0) = 0, a(1) = 2 and a(2) = 0 match the data. The claim is that S(n) never equals a run of the following consecutive primes except at n = 0, 2 and 532. Bob Andriesse computed it for primes < 10^10. A heuristic gives about 1/(1.4 n log n) chance of a hit per n, which diverges like log log n, so the conjecture is probably false but with astronomically large witnesses. A proof is out of reach, and so is a disproof, since kernel computation of Nat.nth Nat.Prime at indices around 10^9 is impossible."
  }
 ]
}
```

## triage:13

```
{
 "candidates": [
  {
   "id": "oeis-a365573",
   "verdict": "open",
   "confidence": 0.002,
   "plan": "Out of reach. The statement says the density of n with no prime in (p_n, p_n + log p_n) tends to exactly exp(-1). That is a Gallagher-type Poisson law for gaps between primes, which is only known conditionally on Hardy-Littlewood prime k-tuples. Nothing in Mathlib gets near it, and even a one-sided bound on the density is unproven. I found no misformalization: n = 0 maps to nth 0 = 2, and Ioc p (2p) correctly covers q < p + log p."
  },
  {
   "id": "oeis-a365739",
   "verdict": "open",
   "confidence": 0.003,
   "plan": "Out of reach. This is an infinite family over N = 10^n, n > 4, of exact optimization statements: the longest totient-nondecreasing chain in [1,N] beats the one in the nonprimes by more than 2. My exact LIS computation (Python, non-strict patience sorting matching the Lean definition) gives differences of 61 at 10^5 and 881 at 10^6, so the statement looks true. A proof needs explicit analytic upper bounds on phi-monotone chains among composites (Pollack-Pomerance-Trevino level) valid for every n, plus a certified upper bound on chains of length 9000+ at 10^5, which Lean cannot practically certify. No small counterexample exists, so no disproof."
  },
  {
   "id": "oeis-a365740",
   "verdict": "open",
   "confidence": 0.002,
   "plan": "Out of reach. The claim is a n + 2 < b n for all n >= 31957, and the threshold is tight: my exact computation against the Lean definitions gives b - a = 2 at n = 31956 and 3 at n = 31957. It holds with no violations up to 10^6, where the gap grows (61 at 10^5, 881 at 10^6). The nonprime chain tracks pi(n) + O(1)-ish for small n, so no cheap bound like a n <= pi(n) - 2 is available near the threshold. A proof needs certified optimal-chain upper bounds near 31957, which is a powerset-sup over 3500-element chains and infeasible in Lean, plus an asymptotic argument for all larger n. It is an open conjecture of Pollack et al."
  },
  {
   "id": "oeis-a365861",
   "verdict": "open",
   "confidence": 0.003,
   "plan": "Out of reach. Injectivity follows from the construction (k not in terms n), as long as each candidate set is nonempty. But surjectivity onto all semiprimes is a permutation conjecture for a greedy sequence, with no known proof technique. Simulating 1500 terms (they start 4, 10, 25, 21, 166, ...) matches the definition, and every semiprime below 3000 has appeared, so the conjecture looks true and there is no disproof. Proving even that each step's set is nonempty needs nontrivial facts about semiprimes in arithmetic patterns."
  },
  {
   "id": "oeis-a367479",
   "verdict": "open",
   "confidence": 0.002,
   "plan": "Out of reach; this is a Collatz-type statement. The definitions reproduce the OEIS terms 0,1,8,2,7,2,6,9,5,4,9,3, and every prime below 2*10^5 reaches 2 (at most 23 steps). A proof needs every chain p -> nextPrime(p + ceil(sqrt p)) to eventually leave the residue class 5 mod 6 at a point that collapses through sqrt. That is a statement about primes in short intervals in residue classes, unproven. The only base cases are P = 2 and 3 (both reach 2), and nothing indicates a misformalization."
  },
  {
   "id": "oeis-a368246",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Taken: open PR 70927 by CydeWeys, titled 'Prove oeis-a368246'. The statement itself is Kotesovec's asymptotic a(n) ~ exp(-gamma)(n-1)!, also very hard."
  },
  {
   "id": "oeis-a368546",
   "verdict": "open",
   "confidence": 0.0005,
   "plan": "This is the Markov uniqueness conjecture (Frobenius 1913), famous and open. It is faithfully formalized with sorted triples a <= b <= c and a' <= b' <= c, so there is no misformalization to exploit. It has only been verified computationally up to large bounds and is proven only for special cases such as c a prime power."
  },
  {
   "id": "oeis-a369272",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt, so it is skipped by rule. It is also a permutation conjecture for a greedy sequence, so it would be open anyway."
  },
  {
   "id": "oeis-a371511",
   "verdict": "open",
   "confidence": 0.003,
   "plan": "Out of reach. The mod (n-1) digit-sum obstruction is provable: a number of length n-1 using each digit 0..n-2 once has digit sum S = (n-2)(n-1)/2 and is divisible by n-1 (n even) or by (n-1)/2 (n odd). With one extra digit, sum S+1 is even modulo an even modulus exactly when n = 3 mod 4. So the claimed digit sum is a lower bound. Equality needs a prime to EXIST for every base n among the smallest length-n numbers with the right repeated digit (1, or 2 when n = 3 mod 4). Proving that is far beyond current number theory, and even nonemptiness of the defining set for all n is needed, since sInf of the empty set = 0. A lexicographic DFS against the exact definition confirms the statement for n = 4..11 (73, 683, 8521, ...), so there is no small disproof."
  },
  {
   "id": "oeis-a371512",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt, so it is skipped by rule. Like a371511, it would need prime existence in every base n, so it would be open anyway."
  }
 ]
}
```

## triage:12

```
{
 "candidates": [
  {
   "id": "oeis-a361129",
   "verdict": "misformalized",
   "confidence": 0.72,
   "plan": "Status: chk.sh gives raw=404, sol=None, and the only PR is the closed statement PR 63006. NOTE: the id IS listed in /tmp/claude-0/taken_prefixed.txt, which the brief says to skip. No competing PR shows up in GitHub search, so if that entry is stale this is the best target in the batch.\n\nThe bug: the Lean `cond` drops OEIS condition (iii), that Ker(m) is not a subset of Ker(b(n-1)). The greedy sequence therefore leaves A360519 at n=48. I checked this in Python against the exact Lean definitions. b(1..48) = 1,6,10,35,21,12,20,55,33,18,14,77,99,15,40,22,143,39,24,28,91,65,30,34,119,63,36,26,221,51,42,38,95,45,48,44,187,85,50,46,69,57,76,52,117,75,70,56. The true A360519 has 58 at n=48. Lean picks b(48)=56, but Ker(56)={2,7} is a subset of Ker(70). So the set for b(49) needs 1<gcd(m,56) and gcd(m,70)=1, which is impossible: coprime to 70 implies coprime to 70^3, and 56 divides 70^3. The set is empty, sInf = 0, b 49 = 0. Then a 48 = 56/(L*R). R uses primeFactors(gcd 56 0) = primeFactors 56, so R = 56 (Nat.factorization_prod_pow_eq_self, support_factorization). L is the product over primeFactors 14 = {2,7}, so L >= 2. Hence a 48 = 0 (Nat.div_eq_of_lt), and Odd 0 is false. Disproof: `theorem OMA.disproof : ¬ type_of% @OMA.S_oeis_a361129.main := fun h => absurd (h.1 48 (by norm_num)) (by rw [a48_eq_zero]; decide)`.\n\nWork needed:\n(1) Lemma next_eq: cond l v, and every m < v fails cond l m, together give next l = v. Prove it with le_antisymm (Nat.sInf_le hv) plus Nat.sInf_mem.\n(2) The empty-set step via Nat.sInf_eq_zero (Or.inr).\n(3) Compute hist 1..48 with 48 next_eq instances. There are about 2700 smaller-m checks, all values are at most 221, and each check is one decide over a concrete list after unfolding the match in cond.\n(4) InC is not kernel-reducible, because primeFactors goes through minFac (well-founded recursion). First prove a decidable equivalent: InC m <-> m = 1 or there exist q <= m and p < q with q | m, p | m, p.Prime, q.Prime (use Finset.one_lt_card and Nat.mem_primeFactors). Put the divisibility tests first so the kernel short-circuits. Also reorder cond so that membership and the gcd tests come before InC. Only 128 of the checks fail solely because m is a prime power.\nThis is a mechanical computation; the main risk is kernel decide cost, mitigated by splitting into 48 small lemmas."
  },
  {
   "id": "oeis-a358209",
   "verdict": "open",
   "confidence": 0.02,
   "plan": "The definition matches the OEIS data (checked to 20000 terms; the smallest missing value is 3677). Because the sum S(n)=sum_{k<=n} sigma(k) does not depend on the sequence, the minimal-missing-element argument reduces the permutation claim to this: every prime p divides S(n) for infinitely many n. For p=2 this is elementary (sigma(k) is odd iff k is a square or twice a square). For general p it is an open distribution question: p divides sigma(n) for almost all n, so S(n) mod p moves rarely, and no known tool forces it to hit 0. The formalization itself is faithful (BijOn, a 1 = 1, and the set is nonempty because multiples of S work). Out of reach."
  },
  {
   "id": "oeis-a358208",
   "verdict": "open",
   "confidence": 0.02,
   "plan": "Faithful formalization; matches the OEIS data (20000 terms, smallest missing value 4297). It reduces to the same open statement as A358209, with aliquot sums: every prime p divides T(n)=sum_{k<=n}(sigma(k)-k) for infinitely many n. That is needed (for primes) and enough (by the minimal-missing argument), but no elementary proof is known for all p. Out of reach."
  },
  {
   "id": "oeis-a357880",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Faithful formalization. The set is always nonempty (m = concatenation value minus the sum works). My computation matches the OEIS data, and every number below 200 appears within 3000 terms. 'Every positive integer appears' is a heuristic substring-statistics conjecture with no structural handle. No small-case falsification is possible. Out of reach."
  },
  {
   "id": "oeis-a360519",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Faithful formalization: it includes condition (iii), so the set is never empty (take p*q with p | a(n-1), p not dividing a(n-2), and q a fresh large prime), it never outputs 0, and it matches all 73 OEIS DATA terms. The claim is an EKG/Yellowstone-type permutation conjecture (a modified Enots Wolley sequence). Even the proved analogues need multi-page structural arguments. Out of reach in 2 hours."
  },
  {
   "id": "oeis-a364201",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "NOTE: listed in taken_prefixed.txt (chk.sh shows nothing open). Faithful formalization: it matches the OEIS data (2000 terms, smallest missing value 1230), the greedy set is nonempty (the full concatenation value minus the sum works), and injectivity holds by construction. 'Every positive integer appears' for a binary-substring greedy sequence is open. Out of reach."
  },
  {
   "id": "oeis-a364456",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "NOTE: listed in taken_prefixed.txt. The definitions check out (f, a, offsets). Conjecture (2) holds for every n <= 120 (sympy isprime and prevprime), so no small counterexample exists. Even if one existed, certifying primality of 100+ digit numbers in the kernel would be very heavy. Part (1), that all primes occur, is open. Out of reach."
  },
  {
   "id": "oeis-a360807",
   "verdict": "open",
   "confidence": 0,
   "plan": "This is the Generalized Riemann Hypothesis for the Dirichlet beta function (L(s, chi_4)). It is a famous open problem, and the statement is faithful."
  },
  {
   "id": "oeis-a358560",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: PR 70078 by rleshner is open. It is also listed in taken_prefixed.txt."
  },
  {
   "id": "oeis-a364883",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: PR 70801 'Prove oeis-a364883' by CydeWeys is open."
  }
 ]
}
```

## triage:15

```
{
 "candidates": [
  {
   "id": "oeis-a379873",
   "verdict": "open",
   "confidence": 0.03,
   "plan": "Unsolved per chk.sh (raw=404, sol=None, only closed PR #62622 which is the statement itself). The formalization is faithful: I ran a Python copy of the exact Lean walk/decode/sInf definition and it reproduces A377091 and A379873. The sInf set is never empty because prev + c^2 for large c is unused. This is the 'every integer appears' conjecture for the greedy square-step walk, a permutation conjecture for a greedy sequence. On 2026-10-29 the OEIS added a note that an AI-assisted proof is under review. A Sept 2026 seqfan post by Caveney says the A377091 case needs many technical cases. A cheap argument fails: take the smallest-code value v that is never visited. After some time the walk must avoid v +/- c^2 forever, but nothing simple rules that out. A real proof needs the global frontier structure (used set close to [-n/2, n/2]), and the step pattern I computed is irregular (many +/-4 and +/-9 detours). A Lean proof through List/sInf in 2 hours is out of reach."
  },
  {
   "id": "oeis-a379874",
   "verdict": "open",
   "confidence": 0.03,
   "plan": "Unsolved (raw=404, sol=None, only closed statement PR #62632). Same walk definition as a379873. Checked in Python against the exact Lean definitions; it reproduces A379874 (0,2,1,4,3,8,7,6,5,9,...). It is the negative-side half of the same 'every integer appears' conjecture. The only known proof is an unpublished multi-case AI-assisted argument that is still under review. There is no short invariant that forces the walk onto -m. Out of reach in 2 hours."
  },
  {
   "id": "oeis-a380450",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (chk.sh itself showed raw=404, sol=None, only closed PR #62964). Skip per brief. On the merits it would be open anyway: (B) needs every count value v to occur, and (A) needs infinitely many repeats, which is prime-distribution-hard."
  },
  {
   "id": "oeis-a380971",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PR #70571 by Robertboy18 with id in the title. It is also listed in taken_prefixed.txt. Skip."
  },
  {
   "id": "oeis-a386525",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unsolved (raw=404, sol=None, only closed statement PR #62597). Faithful: semi(m)=sInf{d+m/d}, k>=1 avoids semi 0 = sInf of the empty set = 0, and i+1<n means n strictly decreasing terms k..k+n-1. I checked it against the OEIS data 1,5,13,37,122,3004,... in Python. Reformulation: semi(N)=min{s : s^2-4N is a perfect square}. Upper bounds on semi come cheaply from explicit factorizations (CRT), but every strict decrease also needs a lower bound on the previous term, which requires knowing that N has no divisor near sqrt(N). The known long runs show this structure: at a(11)=16831081, k+i=(i+1)*prime for i=0..5, i.e. prime k-tuple (Dickson-type) patterns. I tried polynomial families (N=m^2+x with excess J_i constant, lower bounds by 'between consecutive squares'). They force n linear forms in m to be simultaneous squares, which has only finitely many solutions (genus grows). No construction found; genuinely open (Lai-Reinfeld conjecture)."
  },
  {
   "id": "oeis-a387631",
   "verdict": "taken",
   "confidence": 0,
   "plan": "chk.sh reports TAKEN_BY_OPEN_PR: open PRs #71120 (NOELOO6) and #70894 'Prove oeis-a387631' (CydeWeys). Skip."
  },
  {
   "id": "oeis-a392244",
   "verdict": "open",
   "confidence": 0,
   "plan": "Unsolved (raw=404, sol=None, only closed statement PR #62795). Not misformalized: c(n)>=1 always (b=1 gives 2), so there is no 0/0 at small n. The limit 2 is exactly the Bateman-Horn constant ratio: both 2b^2+2b+1 and b^2+1 have discriminant -4, so their odd-prime local factors agree, and at p=2 omega(2)=0 versus 1 gives the factor 2. Proving it needs Bateman-Horn for quadratics. Even the infinitude of primes of the form b^2+1 (Landau's problem) is open. Out of reach."
  },
  {
   "id": "oeis-a398490",
   "verdict": "taken",
   "confidence": 0,
   "plan": "Listed in /tmp/claude-0/taken_prefixed.txt (chk.sh showed raw=404, sol=None, only closed PR #62854). Skip per brief."
  },
  {
   "id": "wpc-3sum-conjecture",
   "verdict": "open",
   "confidence": 0,
   "plan": "Unsolved (raw=404, sol=None, only closed statement PR #62613). I audited the word-RAM model for loopholes that would make it trivially provable or refutable. Every write is masked to w bits, constants are masked, and shifts are taken mod w. The word size w = cWord*(log2 n + 2) gives polynomial universe size, and the bound must hold for all cWord>=2. Memory is addressed by w-bit register values. Halted states are fixed points, so 'exists t' with a time bound is sound. No loophole found. Proving main needs an unconditional n^(2-eps) lower bound for 3SUM (famous open). A disproof needs a truly subquadratic 3SUM algorithm, and the best known algorithms only save polylog factors. The FFT approach costs U log U with U = n^cWord, which is not subquadratic for cWord>=2. Out of reach."
  }
 ]
}
```

## solve:oeis-a332886

```
{
 "id": "oeis-a332886",
 "status": "taken",
 "summary": "I stopped before doing any work. /tmp/claude-0/chk.sh oeis-a332886 printed TAKEN_BY_OPEN_PR: raw=404 and sol=None, but two other people have open PRs with the id in the title (74205 by weizj99 and 73745 by asieke). PR 62694 by jarrettbranch is closed and is the statement itself. /home/user/open-math-agents/proofs/oeis-a332886.lean does not exist, and I did not write anything or push. On the math: the statement in /home/user/open-math-agents/statements/oeis-a332886.lean is false as written at m = 1, so the triage plan is right. For n >= 2 we have p(n) >= 2, and both p(0) = 1 and p(n) divide p(n), so a(n) >= 2. That leaves {n | a n = 1} inside {0, 1}, which is finite. The plan's Lean outline should work, but I did not build or check it. The likely intended statement is m >= 2, since OEIS also gives a(n) = A332887(n) + 2. So this is a literal copy of the OEIS wording that cannot be true, and the orchestrator may want to treat it as misformalized by the source."
}
```

## triage:14

```
{
 "candidates": [
  {
   "id": "oeis-a371904",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unclaimed (raw=404, sol=None, only closed PR 62220). Out of reach. This is a permutation conjecture for a greedy 'smallest unused' sequence (2^a(n) contains a(n-1) as a decimal substring). It is genuinely open. The usual 'least missing m eventually gets chosen' argument does not work: m is only forced once some later term is a substring of 2^m, there are finitely many such substrings, and each occurs at most once. The formalization looks faithful: the set is never empty, and IsInfix on Nat.digits matches substring on the reversed lists. No finite disproof is possible."
  },
  {
   "id": "oeis-a372707",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unclaimed (raw=404, sol=None, only closed PR 62612). This is Graham's 1960 conjecture, that every m other than 1 is 2^x mod x (A036236 records it). It is genuinely open. Single cases are easy with norm_num's pow_mod extension (m=0 via x=1, m=2 via x=3, m=3 via x=4700063497), but no general construction is known, so the statement for all m is out of reach. The formalization is faithful."
  },
  {
   "id": "oeis-a372891",
   "verdict": "open",
   "confidence": 0.02,
   "plan": "Unclaimed (raw=404, sol=None, only closed PR 62384). Only partly provable. Write 2 = u*h with u of 2-power order and h of odd order t>1 (t>1 because p divides no Fermat number). Then 2^(2^n) = h^(2^n) for n >= v2(ord_p 2), so h is in the eventual squaring cycle and h+1 must be a square. If p = 3 mod 8 then u = -1, so h+1 = -1, a non-residue: contradiction, so that class is provable. For p = 5 or 7 mod 8 I found no structural obstruction. p = 13 (5 mod 8, cycle {3,9}) is a valid term, which shows class 5 is not excluded by structure. A C search of all primes up to 10^9 found no anti-elite non-Fermat-divisor prime other than 13 that is not 1 mod 8 (46 terms, all others 1 mod 8). A targeted search of primes with short cycles beyond 10^9 also found nothing, and 2^31-1 fails because 5 is a non-residue. The 5 and 7 mod 8 cases therefore look heuristic, not provable. A disproof would need a counterexample, and none was found."
  },
  {
   "id": "oeis-a372972",
   "verdict": "taken",
   "confidence": 0,
   "plan": "TAKEN: PR 65994 by ivillar is open (raw=404, sol=None). The id is also in taken_prefixed.txt."
  },
  {
   "id": "oeis-a373210",
   "verdict": "taken",
   "confidence": 0,
   "plan": "TAKEN: PR 64434 by SudharsanAnimations is open. The id is also in taken_prefixed.txt."
  },
  {
   "id": "oeis-a374067",
   "verdict": "taken",
   "confidence": 0,
   "plan": "TAKEN: PR 62916 by SudharsanAnimations is open. The id is also in taken_prefixed.txt."
  },
  {
   "id": "oeis-a374068",
   "verdict": "taken",
   "confidence": 0,
   "plan": "TAKEN: PR 63329 by SudharsanAnimations is open. The id is also in taken_prefixed.txt."
  },
  {
   "id": "oeis-a374717",
   "verdict": "taken",
   "confidence": 0,
   "plan": "TAKEN: PR 70591 ('Prove oeis-a374717') by CydeWeys is open."
  },
  {
   "id": "oeis-a375215",
   "verdict": "open",
   "confidence": 0,
   "plan": "Unclaimed (raw=404, sol=None, only closed PR 62615). Part 1 is easy. If n = m*k with m odd and m > 1, then a^k+b^k properly divides a^n+b^n, which therefore cannot be prime (via Odd.add_pow_dvd or the geometric-sum factorization). Part 2 at k=0 says solutions 1 is infinite. Since p1+p2=p3 forces one of p1, p2 to be 2, this is exactly the twin prime conjecture. Part 2 at k=1 is the infinitude of primes of the form p^2+4. Both are open. The conjunction can be neither proved nor disproved."
  },
  {
   "id": "oeis-a379402",
   "verdict": "open",
   "confidence": 0.01,
   "plan": "Unclaimed (raw=404, sol=None, only closed PR 62734). A Python simulation of the exact Lean definitions on primes up to 3e6 reproduces the OEIS corner exactly, so the formalization is faithful. Empirically the columns are mostly decreasing, with occasional jumps. Column 1 runs 1,9,15,54,91,205,194,139,86,357,356,291,869,632,541,... When the first run of R(n-1) and the following run both have length at least 2, the run end moves back by one step. So the conjecture looks false in spirit, but 'eventually' cannot be refuted from finitely many rows. General binary sequences can satisfy the claim (for example, run lengths 1,2,3,...), so a disproof would need infinite information about consecutive primes mod 3. A proof would need at least that every R(n) is infinite, which is in the territory of Shiu-type results on runs of congruent consecutive primes and is not in Mathlib. Out of reach in both directions."
  }
 ]
}
```

