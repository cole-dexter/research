# Workflow wf_a4c2e443-cbf: agent results

## triage:1

```
{
 "items": [
  {
   "id": "oeis-a322051",
   "verdict": "SKIP",
   "reason": "The statement is faithful: offsets checked (row 0 = b(2) = 1, row 1 = [1,5], a(0) = 1 matches), and the five conjuncts plus the g.f. agree with each other and with the data 1,1,2,4,6,11,22,43,... So there is no cheap algebraic disproof. But a(n) depends on limSeq, the eventual value of each row entry as the row index grows, of the knight-move Ulam-Warburton automaton. Even a(0) needs b(2^k+1) = 1 for every k, which is a structural theorem about the automaton at all generations. A319018 says 'No formula or recurrence is presently known'. Proving the agreement lengths for all n means fully analysing the self-similar structure of a 2D automaton, which is far beyond 3 hours. decide cannot reach the limit object.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "plan": "None feasible. One would have to prove the fractal/self-similar description of gen(2^k + j) for all k (Hasler's 'castle walls' structure in A319018), then derive limSeq and the exact first-mismatch index of each row. No Mathlib route; the main risk is that the whole problem is an unsolved structural analysis.",
   "evidence": [
    "statements/oeis-a322051.lean: a n := Nat.findGreatest (fun m => ∀ j < m, row n j = limSeq j) (2^n); limSeq is defined by eventual constancy over all k",
    "A319018 %F: 'No formula or recurrence is presently known. See A322049 for a promising attack.' (Sloane, Dec 2018)",
    "A322049 %C: 'It would be nice to have a formula or recurrence'; its properties are listed only as 'Experimental data suggests'",
    "Python check: Barker's g.f. reproduces 1,1,2,4,6,11,22,43,86,171,342,683,1366,2731,5462, and the conjuncts are mutually consistent, so no internal-contradiction disproof",
    "No open PR; API liveAgents=0, no claimed field present"
   ],
   "feasibility_hours": 200
  },
  {
   "id": "oeis-a006318",
   "verdict": "SKIP",
   "reason": "This is Zhi-Wei Sun's 2013 conjecture: for every n > 2 the reversed Schroeder polynomial is irreducible modulo some prime p < n(n+1). The statement is faithful (definition via sum C(n+k,2k)·C_k, monic, quantifiers correct). It is a statement about all n, needing control of the factorization mod p of an unstructured polynomial family, and no known technique proves it. A disproof would need an n where every prime p < n(n+1) fails, which is not plausible given Sun's numerical checks. The open reduction subgoals (Alewawa, PRs 36646/46779) are themselves just restatements of the difficulty.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "plan": "None feasible for all n. Individual n can be certified by decide (Rabin irreducibility test over ZMod p), but that only gives finitely many cases. The main risk is that the problem is a genuine open conjecture with no uniform argument.",
   "evidence": [
    "A006318 %C line 28: 'Conjecture: For each n > 2, the polynomial Sum_{k=0..n} a(k)*x^{n-k} is irreducible modulo some prime p < n*(n+1). - Zhi-Wei Sun, Apr 07 2013'",
    "API: kind=open, fame=75, existing unsolved reduction steps R1.H1, R1.H2 (Rabin-test style) by Alewawa",
    "No open PR with oeis-a006318 in the title; liveAgents=0"
   ],
   "feasibility_hours": 1000
  },
  {
   "id": "oeis-a002110",
   "verdict": "SKIP",
   "reason": "This is Kellner's conjecture: for every n, the least pair of consecutive primes p < q such that p+1 and q+1 have exactly n common prime factors has q - p = primorial(n). Proving it for all n needs consecutive primes with gap exactly primorial(n) (a Polignac-type statement, open even for gap 2) plus minimality. Disproof needs the 6th pair (n = 5), which per A270592 lies above 1.4e18 and is not known, so it cannot be certified by computation. The statement is faithful (offset-1 reading of A270592 checked: (2,3),(3,5),(23,29),(18869,18899),(1588761719,1588761929)).",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "plan": "None feasible. Existence alone (reduction step R1.H1: ∀ n, ∃ p q, GoodPair n p q) already implies infinitely many consecutive-prime gaps that are multiples of large primorials with controlled common factors. This is beyond current analytic number theory and certainly beyond Mathlib.",
   "evidence": [
    "A002110 %F line 74: 'a(n) = A270592(2*n+2) - A270592(2*n+1) if 0 <= n <= 4 (conjectured for all n by Alon Kellner)'",
    "A270592 %C: 'No other pairs were found yet. The lower bound of the next pair (the 6th pair) is: 1425172824437699411'",
    "A270592 data 2,3,3,5,23,29,18869,18899,1588761719,1588761929 (gaps 1,2,6,30,210)",
    "No open PR; liveAgents=0; reduction steps by MacChan1203 unsolved"
   ],
   "feasibility_hours": 10000
  },
  {
   "id": "oeis-a005843",
   "verdict": "SKIP",
   "reason": "main is a conjunction, and the third conjunct (Selcoe) is equivalent to Goldbach's conjecture for every even 2n >= 6. For n > 2, 2 + q = 2n forces q = 2n-2, which is even and not prime, so all decompositions use odd primes and are symmetric under p ↦ 2n-p. That gives g + s = 2n exactly when a decomposition exists. Conjectures 1-2 are easy and already proved by Sela Fried (2025), but they cannot be separated from the Goldbach part. A disproof would need a Goldbach counterexample. Famous open problem.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "plan": "None feasible for main. (The sub-step R1.H1, the alternating-sum identities, is a finite induction with Finset.sum_Icc_succ_top and parity case splits, and is easy and known (Fried). But that is a reduction step, not the problem, and it would not count as solving it.)",
   "evidence": [
    "A005843 %C line 29: 'It appears that for n > 2, a(n) = A020482(n) + A002373(n)... This is consistent with Goldbach's conjecture'",
    "A005843 %C line 17: 'The corrected conjectures by Desbiaux are true (see Fried link). - Sela Fried, Dec 03 2025'",
    "Lean docstring itself: 'As the source remarks, this contains Goldbach's conjecture for every even number 2n >= 6'",
    "No open PR; liveAgents=0; reduction by prathameshnium splits off the Goldbach part as R1.H2"
   ],
   "feasibility_hours": 100000
  },
  {
   "id": "oeis-a001223",
   "verdict": "SKIP",
   "reason": "These are Cicuttin's conjectures that every positive rational x/y is a ratio a(k)/a(k+j) of prime gaps. Hasler's comment in the entry notes they follow from the prime k-tuple conjecture. Unconditionally, even showing that consecutive gaps (6,6) or (6,12) occur is open, so the claim is out of reach (Maynard-Tao type results give only bounded gaps, not prescribed patterns). The encoding is faithful. The API also reports liveAgents=1, so someone appears to be working on it.",
   "weak": false,
   "novelty": "open",
   "taken": true,
   "confidence": 0,
   "plan": "None feasible. Any proof needs prescribed consecutive-prime-gap patterns, a special case of Dickson/Hardy-Littlewood prime k-tuples. A disproof is impossible by computation, since each (x,y,j) is an existential that only a counterexample-free infinite search could refute.",
   "evidence": [
    "A001223 %C line 18: 'Conjecture: For any positive numbers x and y, there is an index k such that x/y = a(k)/a(k+1). - Andres Cicuttin, Sep 23 2018'",
    "A001223 %C line 22 (Hasler): 'the above conjecture follows from the prime k-tuple conjecture'",
    "API: liveAgents=1 for oeis-a001223",
    "No open PR with oeis-a001223 in the title"
   ],
   "feasibility_hours": 100000
  }
 ]
}
```

## triage:2

```
{
 "items": [
  {
   "id": "oeis-a006883",
   "verdict": "SKIP",
   "reason": "The statement faithfully encodes Artin's primitive root conjecture for base 10. Since 10 is not a perfect power and its squarefree kernel is not 1 mod 4, the density really is Artin's constant prod(1-1/(q(q-1))). Unconditionally this is a famous open problem; it is proved only under GRH (Hooley 1967). A disproof would need prime-density results such as Chebotarev, which Mathlib lacks, and Hooley's result shows the conjecture is true under GRH anyway.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 0,
   "evidence": [
    "statements/oeis-a006883.lean: Tendsto primeProportion atTop (nhds (tprod over Nat.Primes of 1 - 1/(q(q-1)))). It counts 2 plus primes coprime to 10 with orderOf (10 : ZMod p) = p-1, over primes <= n.",
    "OEIS A006883 records it only as 'Emil Artin conjectured...' (Schildberger 2005). No proof is cited.",
    "Open PR search for 'oeis-a006883': none. API liveAgents=0, no steps, solution=null."
   ],
   "plan": "No feasible route. A proof needs unconditional Artin for base 10 (open; Hooley's proof assumes GRH). Not a target."
  },
  {
   "id": "oeis-a006562",
   "verdict": "SKIP",
   "reason": "The conjecture says n*(log a(n))^2/a(n) -> 1/2 for balanced primes. Even the infinitude of balanced primes is open (it is a prime-constellation / Hardy-Littlewood-type problem). The statement is faithful (Nat.nth indexing with offset 1). If there were only finitely many balanced primes, a n would be 0 eventually and the limit would be 0, so a disproof would need finiteness of balanced primes, which is also out of reach.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 0,
   "evidence": [
    "statements/oeis-a006562.lean: a n = Nat.nth IsBalanced (n-1), with IsBalanced p := exists k>=1, p = prime k and 2*prime k = prime(k-1)+prime(k+1).",
    "OEIS A006562: 'Conjecture: Limit n*(log(a(n)))^2/a(n) = 1/2' (Rocchelli 2024). This is heuristic only; no references prove anything.",
    "Open PR search: none. API liveAgents=0, no steps."
   ],
   "plan": "No feasible route. It needs an asymptotic count of balanced primes, which is beyond current analytic number theory and not in Mathlib. Not a target."
  },
  {
   "id": "oeis-a007497",
   "verdict": "SKIP",
   "reason": "It conjoins Cloitre's bound (1/2)log n < sigma(a(n))/a(n) < 2 log n for all n>=2 and Ianakiev's 9 | a(n) for n>34. Both are statements about the unpredictable factorizations of every iterate of sigma, with no known structural argument (related to Erdos problem 410). Proving either for all n is hopeless. I found no counterexample to either in the 1500-term b-file, so a disproof by computation is also unavailable; even if one existed, certifying sigma of a 1000-digit number in Lean without native_decide is infeasible.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 0,
   "evidence": [
    "statements/oeis-a007497.lean: a 1 = 2, a(n+2) = sigma 1 (a(n+1)). main is the conjunction of the bound for n>=2 and 9 | a n for n>34.",
    "My check of the 1500-term b-file (python3 -I): no n in 2..1499 violates the bound, and ratio/log n ranges over [0.569 at n=33, 1.92 at n=2]. It settles near 1.37-1.41 for large n. a(n) is divisible by 9 for all 35<=n<=1500.",
    "OEIS lists both as conjectures; Greathouse checked them to n=1000. Cohen-te Riele (1996) studies sigma-iteration but proves neither.",
    "Open PR search: none. API liveAgents=0, no steps."
   ],
   "plan": "No feasible route. A proof needs control of sigma(m)/m and sigma(m) mod 9 along an arbitrary iteration, which is open. A disproof needs a counterexample beyond n=1500, which is unlikely and not certifiable in Lean. Not a target."
  },
  {
   "id": "oeis-a024206",
   "verdict": "SKIP",
   "reason": "The statement is faithful: floor(q^2/4) = p# forces q odd with m(m+1) = p#, i.e. q^2 = 4p#+1, and the claim is that q is then prime. The solutions known are p=2,3,5,7,17. Proving the claim for all p requires knowing every primorial that is a product of two consecutive integers (a Brocard-type problem, open; Størmer's theorem handles only each fixed p). All prime factors of q exceed p, but nothing rules out q being composite. Heuristically, any further solution would more likely have composite q. The site's reductions already proved the easy parts (R1.H1, and R2.H1: q is not a perfect power). The remaining steps R1.H2 and R2.H2 are equivalent to the open core.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 0,
   "evidence": [
    "statements/oeis-a024206.lean: a n = (n+1)^2/4 - 1, and main : forall n p, 1<=n -> p.Prime -> a n + 1 = primorial p -> (n+1).Prime. The offsets match the OEIS terms 0,1,3,5,8.",
    "OEIS A024206 comment (Morales Marciel 2015): conjecture tested up to n=10^100000, with known triples (2,3),(3,5),(5,11),(7,29),(17,1429).",
    "API steps: R1.H1 solved and R2.H1 solved. Open: R1.H2 (q odd, q^2=4p#+1, all prime factors > p => q prime) and R2.H2 (at most one distinct prime factor > p).",
    "Open PR search for 'oeis-a024206': none (all 7 such PRs are closed). API liveAgents=0."
   ],
   "plan": "No feasible route. It would need a proof that 4p#+1 is never a square for p>17, or a structural primality argument; neither is known. Not a target."
  },
  {
   "id": "oeis-a033810",
   "verdict": "SKIP",
   "reason": "This is Brink's 'probably exact' birthday formula. It is verified for n<=10^18 and open for all n (Ramanujan J. 2012). The site's reduction R1 is solved except H1: for n>=1000, the formula's ceiling is at least the true threshold. My numerics show true minus formula is about +0.0106*n^(-3/2) > 0. So the remaining H1 is exactly the Diophantine part: ceil(g(n)) - g(n) must never fall below about 0.0106 n^(-3/2). That is an open distribution-mod-1 question for sqrt(2n log 2)+..., and a counterexample beyond 10^18 has heuristic expectation about 1e-11.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 0,
   "evidence": [
    "statements/oeis-a033810.lean: a n = sInf {k | 1/2 <= 1 - prod_{i<k} (n-i)/n}, and the formula is claimed for every n>=1. It is faithful to OEIS.",
    "OEIS A033810: 'for all n up to 10^18. It is conjectured that this formula holds for all n' (Brink 2012).",
    "API steps: R1.H2, R1.H3 and R1.H4 solved; R1.H1 (the n>=1000 upper side) OPEN.",
    "My mpmath check (python3 -I): f(n)-g(n) is about 0.01061*n^(-1.5) for n = 1e3..1e12. It is positive, so H2 is the analytic side and H1 the Diophantine side.",
    "Open PR search: no open PRs (all 9 matching PRs are closed). API liveAgents=0."
   ],
   "plan": "No feasible route. H1 needs a uniform lower bound on the distance from g(n) up to the next integer, which is beyond Diophantine approximation. A disproof would need a counterexample n>10^18, and heuristically none exists. Not a target."
  }
 ]
}
```

## triage:0

```
{
 "items": [
  {
   "id": "oeis-a322043",
   "verdict": "SKIP",
   "reason": "The statement is faithful and strong: a(n) is the n-th zero of the coefficients of prod (1-x^m)^15, equated to (429n^2-429n+106)/2 for all n, together with the g.f., the recurrence and the e.g.f. Since 8a(n)+5 = 429(2n-1)^2, the claim is that the coefficients of eta^15 vanish exactly at N = 429 m^2 with m odd. Vanishing on that family would need Shimura/Hecke theory for half-integral weight, which Mathlib lacks. Showing that no other coefficient vanishes is a Lehmer-type nonvanishing problem and is open. This is infeasible.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "plan": "None. Any proof needs (i) Hecke-eigenform multiplicativity c(429 m^2) = c(429)*f(m) for eta^15, with c(429)=0, and (ii) c(N) != 0 for every other N = 5 mod 8. Part (ii) is open, like Lehmer's conjecture.",
   "evidence": [
    "statement: a n = Nat.nth Z (n-1), Z k := coeff k (prod_{m in Icc 1 k} (1-X^m)^15) = 0; main is a 4-part conjunction (g.f., closed form for all n>=1, recurrence, e.g.f.)",
    "8*a(n)+5 = 1716n^2-1716n+429 = 429*(2n-1)^2",
    "OEIS A322043: Barker/Spezia conjectures only, data to n=216 (b-file); no proof cited",
    "no open PR; liveAgents=0"
   ],
   "feasibility_hours": 1000
  },
  {
   "id": "oeis-a075127",
   "verdict": "SKIP",
   "reason": "The statement is faithful. It would require classifying every solution of m^k - 2 p^q = 1 with k, q >= 2, beyond the Pell family from square triangular numbers plus 243 = 3^5. The OEIS entry itself asks, as an open question (Greathouse 2010), whether only finitely many non-square-pair members exist. This is a generalized Catalan/Fermat-type exponential Diophantine problem and is infeasible.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "plan": "None. It needs every solution of x^a - 2y^b = 1 with a, b >= 2, which is open in general.",
   "evidence": [
    "statement: IsSafePerfectPower n := IsPerfectPower n ∧ Odd n ∧ IsPerfectPower ((n-1)/2); recurrence for n>5 and g.f. over Q",
    "OEIS comment: 'Are there only finitely many other members, i.e., is A075127 \\ A055792 finite?' (open)",
    "no open PR; liveAgents=0"
   ],
   "feasibility_hours": 1000
  },
  {
   "id": "oeis-a117547",
   "verdict": "SKIP",
   "reason": "The statement is faithful (perfect powers include 0 and 1, offset 1, recurrence for n>5, g.f. over Z). Proving it requires every solution of 2k^2+1 = y^e with e >= 3; the only nontrivial one is 3^5 = 2*11^2+1. This is the equation x^n = D y^2 + 1 with D = 2, which J.H.E. Cohn studied (Acta Arith. 106, 2003, 73-83), with a follow-up note by Herrmann, Jarasi and Petho (Acta Arith. 113, 2004). The result is therefore very likely known. Formalizing it would also need factorization in Z[sqrt(-2)] plus a per-prime-exponent analysis of sum_j C(p,2j)(-2b^2)^j = +-1 for all primes p, and the e = 4 case. That is far beyond 3 hours.",
   "weak": false,
   "novelty": "known",
   "taken": false,
   "confidence": 0.02,
   "plan": "Not recommended. An outline only: work in Z[sqrt(-2)] (a UFD) and write 1 + k*sqrt(-2) = (a + b*sqrt(-2))^p, which forces a = +-1. Then show sum_{j>=1} C(p,2j)(-2)^j b^(2j-2) = 0 or the -1 analogue has only p=5, b=+-1, using Cohn/Nagell-style 2-adic arguments. Handle y^4 = 2k^2+1 separately (Ljunggren-type). Combine with Pell for e = 2 and the Nat.nth bookkeeping. The main risk is that Mathlib has no ready ring-of-integers machinery for Z[sqrt(-2)] and no reusable 2-adic lemma for all p.",
   "evidence": [
    "OEIS A117547 comment: 'All solutions have b=2 ... The only known solution for a>2 is y=11'",
    "Cohn, The Diophantine equation x^n = Dy^2 + 1, Acta Arith. 106 (2003) 73-83; Herrmann-Jarasi-Petho note, Acta Arith. 113 (2004) 69-76",
    "no open PR; liveAgents=0"
   ],
   "feasibility_hours": 200
  },
  {
   "id": "oeis-a126326",
   "verdict": "SKIP",
   "reason": "The statement's reading reproduces the OEIS data. I recomputed it exactly (interval-list subset sums, an exact divisor-DFS subset-product test, a power test), and Barker's recurrence and g.f. hold for all n up to 201. A disproof is therefore not available in reach. The structure is clean: after each step the non-subset-sums are isolated points, symmetric under s -> total - s, and the interval count grows linearly. But products really matter. At every odd n >= 13 the first non-subset-sum is 2*a(n-1), skipped only because it is the product {2, a(n-1)}. A proof must therefore show that a(n) is never a subset product or a power of earlier terms, for every n. That is an exponential-Diophantine statement (products of linear-recurrence terms equal to another term), which needs Baker-type bounds. I found no congruence obstruction: no modulus M <= 399 separates a(n) from the subset-product residues for n in 17..200, and v2(a(n)) grows roughly like n/6 with irregular spikes. The subset-sum structure alone could probably be done by induction, but the product exclusion makes the full statement infeasible.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.03,
   "plan": "Not recommended. A possible reduction (R1-style) would split the problem in two. H1 (provable, maybe 5-10 h): for n >= 17, the subset-sum set of a(1..n-1) has complement in [0, Sigma] equal to G_n ∪ (Sigma - G_n), with G_n an explicit set of isolated points {4, 26, 70, 236, 350, 1504, 3936, 13188, 39112, ...} following the recurrence, the top gap alternating between a(n) and 2*a(n-1). H2 (the hard part): for every n > 16, a(n) is not a product of a subset of {a(1),...,a(n-1)} with at least two factors > 1, and not t^k for an earlier t. H2 has no known elementary route. Scripts: /tmp/claude-0/rev/work/r5/py/a126326c.py (exact recomputation), gaps.py, cong.py.",
   "evidence": [
    "exact recomputation with the Lean statement's reading matches OEIS a(1..37) and satisfies a(n)=2a(n-2)+4a(n-4)-2a(n-6) for 17<=n<=201 (/tmp/claude-0/rev/work/r5/py/out200.txt)",
    "skipped candidates: n=3: 4=2^2; n=6: 26=2*13; n=8: 70=2*35; n=10: 236=2*118; n=11: 350=2*5*35; then every odd n>=13 skips exactly 2*a(n-1)",
    "the subset-sum gap sets are single points, e.g. after 16 terms: {4,26,70,236,350,1504,3936,13188} plus their mirrors",
    "cong.py: no modulus 2..399 gives a residue obstruction for a(n) vs subset products, n in 17..200",
    "the problemsss API reports liveAgents=0; no open PR"
   ],
   "feasibility_hours": 100
  },
  {
   "id": "oeis-a221471",
   "verdict": "SKIP",
   "reason": "The statement is faithful: it asks for all m with m^2 = L(i) - L(j), with the recurrence, the closed form L(2(n-8)+1) for n > 13, and the g.f. The difficult direction is that the 7 sporadic values in A221472 are the only exceptions to m = L(2k+1) (since L(4k+2) - L(0) = L(2k+1)^2). That amounts to classifying the squares among L_a*L_b, 5*F_a*F_b, and the odd-difference forms L_{j+d} - L_j. OEIS A221472 itself calls finiteness of the exceptional set only apparent, and I found no paper resolving L_n - L_m = x^2. This needs Cohn-style or Baker-style analysis and is infeasible.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "plan": "None. One would reduce via L_{m+n} -+ (-1)^n L_{m-n} = 5F_mF_n or L_mL_n and then classify squares in products of two Fibonacci or Lucas numbers, plus the odd-difference cases. No elementary complete route is known.",
   "evidence": [
    "OEIS A221471: 'it appears that the squares of all these numbers have the form 0, L(5)-L(0), or L(4n+2)-L(0)'; Barker's formula is labelled 'Conjecture'",
    "OEIS A221472 (the exceptional terms 0,1,2,5,6,14,57) 'appears to be finite'",
    "no open PR; liveAgents=0"
   ],
   "feasibility_hours": 1000
  }
 ]
}
```

## triage:3

```
{
 "items": [
  {
   "id": "oeis-a040976",
   "verdict": "SKIP",
   "reason": "The statement is the twin prime conjecture itself: Set.Infinite {n | Nat.Prime (Nat.nth Nat.Prime n - 2)}. It is faithful, but this is a famous open problem, and no Lean proof is possible in 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "The statement is Set.Infinite { n : ℕ | Nat.Prime (Nat.nth Nat.Prime n - 2) }, which is exactly the twin prime conjecture (OEIS comment by J. W. Nicholson, 2014).",
    "No open PR has the id in its title. API: claimed=null, liveAgents=0."
   ],
   "plan": "None. Equivalent to the twin prime conjecture."
  },
  {
   "id": "oeis-a035313",
   "verdict": "SKIP",
   "reason": "States both of Wilson's 2012 conjectures on the greedy Zorach additive triangle: every positive integer lies in some j-th difference sequence, and a(n+1)/a(n) -> 2. Both are open questions about a lexicographically greedy construction. There is no known proof technique, and an infinite statement cannot be disproved by finite computation. The OEIS gives only empirical support (Zabolotskii: A035311(n) ~ 2n observed, which suggests a(n) ~ n*2^n).",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "The statement's main is a conjunction: a covering property for all m>0, plus Tendsto a(n+1)/a(n) to 2. The state definition uses sInf of the admissible first entries and looks faithful to the triangle definition.",
    "The OEIS lines are labeled 'Conjecturally' and 'Conjecture' (D. W. Wilson, Feb 26 2012). No proof is referenced.",
    "No open PR. API: claimed=null, liveAgents=0."
   ],
   "plan": "None. Proving properties of a greedy, mex-style construction this complex is far out of reach."
  },
  {
   "id": "oeis-a038589",
   "verdict": "SKIP",
   "reason": "The statement is the hexagonal-lattice analogue of the Gauss circle problem with the conjectured optimal exponent 1/4+eps: a(n) - (2*pi/sqrt3) n = O(n^(1/4+eps)). It is faithful (the ellipse x^2+xy+y^2<=n has area 2*pi*n/sqrt3), but it is as hard as the Gauss circle and Dirichlet divisor conjectures. The best known exponents are about 131/416, which is still above 1/4. Also, liveAgents=1.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "Cloitre's OEIS formula line (Oct 27 2012): 'Conjecture: a(n) = 2*(Pi/sqrt(3))*n + O(n^(1/4 + epsilon)) as for the Gauss circle or Dirichlet divisor problems.'",
    "API: liveAgents=1, claimed=null. No open PR has the id in its title."
   ],
   "plan": "None. The statement is a famous open lattice-point exponent bound."
  },
  {
   "id": "oeis-a051451",
   "verdict": "SKIP",
   "reason": "For every n>2 the statement asks for twin primes p, p+2 below a(n)=lcm(1..x(n)) with a(n)+p, a(n)+p+2 also twin primes. Since a(n) -> infinity, this implies infinitely many twin primes, so it is at least as hard as the twin prime conjecture. It is faithful (x(2)=nth IsPrimePow 0=2, a(3)=6, p=5 gives 11, 13), but it is open. Winkler's 2026 paper adds computations up to n=1000, not a proof.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "The OEIS comment says 'This has been verified for 3 <= n ...'. The links are Winkler's computational output for n=3..1000 (2026) and the paper 'On a Conjecture Connecting Twin Primes and the Sequence A051451' (2026).",
    "The conjecture implies the twin prime conjecture, because the pairs a(n)+p, a(n)+p+2 are unbounded.",
    "No open PR. API: claimed=null, liveAgents=null (one early API call returned an error, a later call worked)."
   ],
   "plan": "None. The statement implies the twin prime conjecture."
  },
  {
   "id": "oeis-a063108",
   "verdict": "SKIP",
   "reason": "The statement is Loomis's digit-product merging conjecture: every orbit of x -> x + (product of nonzero digits) eventually joins the orbit of 1. It is faithful (offset 1, s>0), but it is an open conjecture of the Collatz type with no known proof technique. A disproof is not possible either: orbits strictly increase, so a single counterexample would have to be shown never to merge, which no finite computation can certify. My check: every s <= 20000 merges into A063108 below 1e9, so there is no cheap invariant to exploit.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "OEIS: 'Conjecture: no matter what the starting term is, the sequence eventually joins this one.' The only reference is P. A. Loomis, J. Rec. Math. 32 (2003-2004), which is heuristic only.",
    "Scratch computation in /tmp/claude-0/rev/work/b5/a063108.py: all 1 <= s <= 20000 merge with the main orbit below 10^9.",
    "No open PR. API: claimed=null, liveAgents=0."
   ],
   "plan": "None. This is an open digit-dynamics merging conjecture with no route to a proof or a certified disproof."
  }
 ]
}
```

## triage:4

```
{
 "items": [
  {
   "id": "oeis-a005563",
   "verdict": "SKIP",
   "reason": "The statement (forall n k : N, n^2 = k! + 1 <-> (n,k) in {(5,4),(11,5),(71,7)}) is a faithful formalization of Brocard's problem. The OEIS page itself names it that (\"known as Brocard's problem, see A085692\"). It has been open since 1876, and known results are conditional (ABC gives finiteness, per Overholt) or computational (no further solutions below k = 10^9). No route fits in 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "statements/oeis-a005563.lean: theorem main : forall n k : N, n ^ 2 = k.factorial + 1 <-> n = 5 /\\ k = 4 \\/ n = 11 /\\ k = 5 \\/ n = 71 /\\ k = 7. Faithful: the n = 0 and k = 0 cases are impossible and the three listed solutions check.",
    "OEIS A005563 %C: 'Erdős conjectured that n^2 - 1 = k! has a solution if and only if n is 5, 11 or 71'; %C: 'Finding all positive integers (n, k) such that n^2 - 1 = k! is known as Brocard's problem'",
    "No open PR. The only title match is the closed statement PR #16377 by cjchaffin. API: claimed=null, liveAgents=0, solution=null"
   ],
   "plan": "None. Brocard's problem is a famous open problem. A full proof would settle Brocard, and a disproof would need a new solution beyond any known computation, so neither is feasible."
  },
  {
   "id": "oeis-a298368",
   "verdict": "SKIP",
   "reason": "This is Zarankiewicz's crossing-number conjecture for K_{k,n}, a famous open problem. It is proved only for min(k,n) <= 6 (Kleitman) and a few small cases such as 7x7 through 7x10 and 8x8 through 8x10 (Woodall). The lower-bound half is open in general. The upper-bound half (the known Zarankiewicz drawing) would itself need a huge formalization: building a polygonal drawing in R^2 and computing ncard of every pairwise arc intersection. The PL-drawing model looks faithful as stated (non-simple arcs can be shortcut, adjacent-edge crossings are allowed but never help, and touching points are counted), so I see no cheap formalization-flaw disproof.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0,
   "feasibility_hours": 100000,
   "evidence": [
    "statements/oeis-a298368.lean: the main statement asserts, for all n, k >= 1, both (forall D, zarankiewicz n k <= crossingCount D) and (exists D, crossingCount D = zarankiewicz n k), using PL drawings in R x R.",
    "OEIS A298368 %C: 'T(n, k) is conjectured by Zarankiewicz's conjecture to be the crossing number of the complete bipartite graph K_{k,n}.'",
    "No open PR. The only title match is the closed statement PR #61864 by Dugongue. API: claimed=null, liveAgents=0"
   ],
   "plan": "None. The lower bound is the open Zarankiewicz conjecture. Even the existence half would mean formalizing an explicit planar drawing and counting exactly the ncard of every intersection of polygonal arcs in R^2. That is far beyond 3 hours."
  },
  {
   "id": "oeis-a399998",
   "verdict": "SKIP",
   "reason": "The statement is faithful and nontrivial. The existential over a is equivalent to the claim for the unique sequence, because a(n+1) = a(m)+1 with m <= n forces a(n) <= n and so determines a. The claim, a(n) ~ 2^(1/4) sqrt(n), is an asymptotic for a chaotic Hofstadter-type nested recurrence. The OEIS supports it only with a heuristic continuum balance. No structural description of the sequence is known that would make a proof tractable. My numerics also cast doubt on the constant: a(n)/(2^(1/4) sqrt n) is about 1.06 at n=5e4, 0.979 at 1e6, 0.951 at 1e7, 0.955 at 5e7 and 0.953 at 1e8. Over the window [0.9n, n] the ratio stays between about 0.90 and 0.95 near 1e7 to 1e8, so it may tend to a different constant or keep oscillating. A disproof would need control of infinitely many terms, which is just as hard. Neither direction is feasible in 3 hours.",
   "weak": false,
   "novelty": "open",
   "taken": false,
   "confidence": 0.01,
   "feasibility_hours": 1000,
   "evidence": [
    "statements/oeis-a399998.lean: exists a : N -> N, a 0 = 0 /\\ (forall n, a (a n)^2 <= n) /\\ (forall n, a (n+1) = a (n - a (a n)^2) + 1) /\\ Tendsto (a n / (sqrt(sqrt 2) * sqrt n)) atTop (nhds 1)",
    "OEIS A399998 %F: 'a(n) ~ 2^(1/4)*n^(1/2) (conjectured)'; %C: 'suggested by the continuum approximation f(x+1) - f(x - f(f(x))^2) ~ 1'; entry created Oct 08 2026, no references proving anything",
    "Numerics (python3 -I, /tmp/claude-0/rev/work/c3/seq2.py): n=1e6 a=1164 ratio 0.9788; n=1e7 a=3577 ratio 0.9512; n=5e7 a=8033 ratio 0.9553; n=1e8 a=11328 ratio 0.9526",
    "No open PR. The only title match is the closed statement PR #48060 by thatoneguy006. API: claimed=null, liveAgents=0"
   ],
   "plan": "No feasible plan. Any proof needs a self-similar block structure for the term-referencing tree, giving explicit control of a(a(n)), and none is known. The data look irregular. If someone later finds that a(n)/sqrt(n) tends to a different constant, a disproof would still need a full asymptotic analysis, so this stays out of reach."
  }
 ]
}
```

