# Review pre-screen: cole-dexter's pending accepted proofs (13 ids)

This is a read-only pre-screen made on 2026-11-29. For each id I compared the merged statement (`upstream/main:statements/<id>.lean`) and proof header with the OEIS entry, read through the JSON API, and with the site record (`/api/problems/<id>`). I calibrated against `content/open_review.json` and the checklist in VERIFY.md section 3. The verdicts are predictions, not reviews.

Limits of what I could check: mathoverflow.net and arxiv.org are not reachable from this session. I did not search the contents of the large prior-art collections (trureturing, thatnealpatel/proofs, Blanco Gómez's Zenodo records); I only checked their file names, and none of these A-numbers appears in them. A reviewer will search those collections, so each "no prior proof found" below is provisional.

---

## mo-456138: binary-expansion sequence, b(p(n)) = 2^(n-1)

**Catalogued conjecture (site record):** "Let a(n) = (2g(n)+1)2^(ℓ(n)-h(n)), a(0)=0, g(n)=a(n-2^ℓ(n)), h(n)=[g(n)>0](wt(g(n))-1) ... Let b(n) be an integer sequence such that b(0)=0, b(n)>b(n-1) and it contain all numbers from the sequence a(n). I conjecture that for n>0 we have b(p(n)) = 2^(n-1)." (The UPD1 and UPD2 rewriting rules and the PARI code follow.)

**Lean main (abbreviated):** `a` is defined by the recursion with `Nat.log 2`, `(Nat.digits 2 g).count 1` and natural subtraction in the exponent, and `b n = Nat.nth (fun m => ∃ k, a k = m) n`.
`∀ n, 0 < n → b (Fintype.card (Nat.Partition n)) = 2 ^ (n - 1)`

**Fidelity:** Faithful.
- `b` is the increasing enumeration of the range of `a`, and `b 0 = 0` because `a 0 = 0`.
- `p(n)` is the real partition count.
- The one possible loophole is the natural subtraction `ℓ - h` (truncation when h > ℓ). I checked numerically that h(n) ≤ ℓ(n) for every n < 2^20, so the truncation never fires there and the Lean `a` equals the PARI `a`.
- I also checked that `a` is injective on [0, 2^20) and that b(p(n)) = 2^(n-1) holds for n ≤ 19.
- No degenerate case: n > 0, and the range of `a` is infinite.

**Novelty:** I could not read the MathOverflow thread, so I cannot see whether an answer already proves this. The UPD1 rule ("1xyz → 110xyz and 1XYZ") looks like a binary encoding of partitions, which suggests the identity may be a known bijection. A reviewer must check the thread's answers and comments, and search OEIS for the sequence b. The proof (406 lines, structural, via an auxiliary list encoding `Fl`) credits no one. Nothing on the site looks like a twin.

**Predicted verdict: LIKELY CONFIRMED** on fidelity. Novelty is **UNCLEAR** until someone reads the MO thread; an answer there could make it "known".
Links: https://mathoverflow.net/questions/456138, https://lefttosolve.com/api/problems/mo-456138

---

## oeis-a046363: ternary Goldbach ⇒ infinitely many triprime terms

**Catalogued conjecture:** "Conjecture: a(n) can be approximated with the formula c*n^k, c ≈ 0.46, k ≈ 1.05. · The ternary Goldbach Conjecture implies that this sequence contains infinitely many terms of A014612 (triprimes). · Regarding the 2019 conjecture ... the correct value of 'c' is greater than 5."

**Lean main:** `TernaryGoldbach → Set.Infinite {m | IsTerm m ∧ IsTriprime m}`

**Fidelity:**
- The implication is stated faithfully.
- The growth "conjecture" is informal, and McEachen's 2024 comment in the entry already refutes it numerically. Leaving it out is fine.
- The hypothesis (every odd n > 5 is a sum of three primes) is **Helfgott's theorem (2013)**, so the hypothesis is true and the implication is in effect unconditional.

**Novelty:** None of substance.
- Beregovsky's remark carries its own one-line argument: if P = p+q+r is prime, then pqr is a triprime term.
- The 50-line Lean proof is exactly that argument plus "infinitely many primes".
- The same entry also gives Sariyar's 2019 proof that the sequence is infinite.
- This matches the site's "known" precedents for near-definitional implications (oeis-a159999 "nothing open is settled", oeis-a249760, oeis-a343901).

**Predicted verdict: AT RISK (known / trivial).**
Links: https://oeis.org/A046363, https://oeis.org/A014612, Helfgott arXiv:1312.7748

---

## oeis-a059861: gaps 2 and 4 in RRS(primorial) both equal Π_{i=2..n}(prime(i)−2)

**Catalogued conjecture:** "Also a(n) is the exact number of d=2 and also d=4 differences in dRRS[modulus=n-th primorial]; see A049296."

**Lean main:** `∀ n ≥ 2, gapCount (primorialN n) 2 = a n ∧ gapCount (primorialN n) 4 = a n`. Here `gapCount m d` counts the r in [0,m) with r and r+d coprime to m and no coprime integer strictly between them.

**Fidelity:** Good.
- The restriction to n ≥ 2 is justified. For n = 1 the modulus is 2, every gap is 2, and the d=4 count is 0, not 1, so the example line in the entry is wrong at n = 1. Starting at n = 2 is the honest reading.
- One small point: the d=2 claim at n = 1 (true, and trivial) is dropped. A reviewer is unlikely to object.

**Novelty:** Weak.
- The entry already holds Greg Tener's formula (Oct 2021): a(n) = #{r mod P : gcd(r,P) = gcd(r+2,P) = 1}. That is the CRT count, and it is the core of the d=2 half.
- The step from "r, r+2 coprime" to "gap exactly 2" is automatic, since r is odd. The d=4 half needs only the extra remark that 3 | r+2.
- The counts n_2(p#) = n_4(p#) = Π_{3≤q≤p}(q−2) are standard in F. B. Holt's work on the gaps in the Eratosthenes sieve (Holt & Rudd, arXiv:1408.6002, and earlier Holt papers). I could not open arXiv to quote the exact lemma, so a reviewer should confirm it.
- The entry also links S. Brown, arXiv:2311.06873, Table 1, which tabulates these gap counts.
- In the entry the claim is stated as a fact, not as a conjecture.

**Predicted verdict: AT RISK (known).** The result is classical CRT and singular-series bookkeeping, recorded in Holt's papers and half-recorded in the entry itself (Tener 2021).
Links: https://oeis.org/A059861, https://arxiv.org/abs/1408.6002, https://arxiv.org/abs/2311.06873

---

## oeis-a060305: Wall's conjecture ⇒ π(p^k) = π(p)·p^(k−1)

**Catalogued conjecture:** "Assuming Wall's conjecture (which is still open) allows one to calculate A001175(m) when m is a prime power since for any k >= 1: A001175(prime(n)^k) = a(n)*prime(n)^(k-1)."

**Lean main:** `WallConjecture → ∀ n k, 1 ≤ n → 1 ≤ k → pisano (prime n ^ k) = a n * prime n ^ (k - 1)`, where `WallConjecture := ∀ p prime, pisano (p^2) ≠ pisano p`.

**Fidelity:** Faithful. Wall's conjecture is rendered in its standard form, π(p²) ≠ π(p). The `pisano` definition through sInf of {k > 0 : F_k ≡ 0, F_{k+1} ≡ 1} is correct, and the sInf ∅ case never occurs.

**Novelty:** None. The implication is **D. D. Wall, "Fibonacci series modulo m", Amer. Math. Monthly 67 (1960)**, Theorem 5: if t is the largest exponent with π(p^t) = π(p), then π(p^e) = p^(e−t)·π(p) for e ≥ t. Wall's paper is linked from the entry itself. Only the Wall–Sun–Sun hypothesis is open, and the implication is the textbook lifting-the-exponent argument.

**Predicted verdict: AT RISK (known).** This is the most clear-cut "known" case in the set.
Links: https://oeis.org/A060305, https://www.jstor.org/stable/2309169, https://en.wikipedia.org/wiki/Pisano_period

---

## oeis-a145053: n×n arrays, 3×3 blocks summing to 2; second differences 48·9^(k−1)

**Catalogued conjecture:** "Second differences of (a(3k), a(3k + 1), a(3k + 1)) and (a(3k + 1), a(3k + 2), a(3k + 3)) appear to be 48 * 9^(k - 1). Based on this conjecture, we would have a(15) = 306435." (Corneth, 2015)

**Lean main:** `∀ k ≥ 1, a(3k+2) − 2a(3k+1) + a(3k) = 48·9^(k−1) ∧ a(3k+3) − 2a(3k+2) + a(3k+1) = 48·9^(k−1)`, where `a n` = ncard{good n×n arrays}/3 in ℚ.

**Fidelity:** Good, and the right way round.
- The literal first triple (a(3k), a(3k+1), a(3k+1)) has second difference a(3k) − a(3k+1) = 15 − 71 = −56, so the literal reading is plainly a typo. The statement encodes the corrected reading with a(3k+2). I checked that reading against the data: 175 − 142 + 15 = 48, 327 − 350 + 71 = 48, 2079 − 1974 + 327 = 432, 3603 − 4158 + 987 = 432.
- This is the reverse of the loophole the site flags (a disproof that exploits a misprint), so it should be welcomed. The reviewer will want the typo correction stated explicitly, and the docstring does that.
- The array encoding (zero outside the square, all 3×3 windows) is correct. For n ≥ 3 the set of arrays is finite. Division in ℚ is harmless.

**Novelty:**
- The entry has no proof, and its keyword is "more".
- The sibling oeis-a145052 (blocks summing to 1) was **confirmed** ("a genuine (if elementary) classification ... no prior proof found").
- A145053 belongs to the same Hardin family with another constant, so a reviewer may note the twin relation. Sum = 2 is substantively harder, though (885-line structural proof), so I would not expect a discount.

**Predicted verdict: LIKELY CONFIRMED.** Small twin-family caveat; Blanco Gómez and the other collections still need a search.
Links: https://oeis.org/A145053, https://oeis.org/A145052

---

## oeis-a124254: forest-and-trees visibility count

**Catalogued conjecture:** "Conjecture: a(n) is the number of pairs of coprime numbers (x,y) such that x <= y and x^2 + y^2 < n^2. ... How important is the decreasing function 1/n ...? Does the sequence change if this function changes?" (Cicuttin 2023)

**Lean main:** `∀ n ≥ 2, a n = ncard {(x,y) : 0 < x ≤ y, gcd = 1, x²+y² < n²}`. Here `a n` = ncard{visible trunks}/8. Trunks are closed discs of radius 1/n at the nonzero lattice points. A trunk is visible if some point z of it is joined to the origin by a segment that meets no other trunk.

**Fidelity:** Careful and, as far as I can see, correct.
- Closed discs make tangency count as obscured. That matches the entry's own example: at n = 5, (4,3) is hidden by (3,2) and (1,1), each tangent to 4y = 3x. This is exactly what makes the strict `<` right.
- Checks: n = 5 gives 5 pairs, 8·5 = 40 visible, matching the example. n = 2 gives 1, matching.
- The pair (1,1) correctly accounts for both the axis trunks and the diagonal trunks: 8a(n) = 4 + 4 + 8(a(n)−1).
- The natural-number `/8` and the ncard of a possibly infinite set do not matter, because equality is proved.
- The open-ended follow-up questions ("how important is 1/n?") are not stated. That is correct; they are not precise.

**Novelty:** No proof in the entry. The relevant literature is Pólya's orchard problem: Allen, "Pólya's orchard problem", AMM 93 (1986); C. P. Kruskal, "The orchard visibility problem and some variants", J. Comput. Syst. Sci. 74 (2008). Kruskal in particular determines which trees are visible for a given radius, and may already contain the exact rule "primitive (x,y) visible iff x²+y² < n² for r = 1/n". A reviewer must check Kruskal 2008 before confirming. I could not open it.

**Predicted verdict: LIKELY CONFIRMED,** with a literature risk (Kruskal 2008) of turning into "known".
Links: https://oeis.org/A124254, https://doi.org/10.1016/j.jcss.2007.10.002 (Kruskal 2008; DOI from memory, verify), https://en.wikipedia.org/wiki/Orchard_visibility_problem (title from memory, verify)

---

## oeis-a072768: iterates of RASTxx from A072643 converge to A071673

**Catalogued conjecture:** "Differs from A071673 first time at the position n=37 ... RASTxx(A072768) differs from A071673 first time at the position n=704, which leads to conjecture that the repeated applications of RASTxx starting from A072643 converge towards A071673, the fixed point of RASTxx transformation." (Karttunen 2002)

**Lean main:** `rastxx A071673 = A071673 ∧ ∀ n, ∃ m₀, ∀ m ≥ m₀, (rastxx^[m] A072643) n = A071673 n`

**Fidelity:** The transcription is faithful. The definitions reproduce the data (I checked a(1..3) = 1, 2, 2 by hand), and pointwise convergence is the natural reading. But the content is degenerate:
- **A071673 is defined** (its name: "a(0)=0; then reading the table T(x,y) = a(x)+a(y)+1 in antidiagonal fashion") as exactly the fixed point of `rastxx`. So the first conjunct holds by `rfl`/`simp` from the definitions.
- RASTxx(f)(n+1) depends only on f at indices ≤ n. Hence **for any starting sequence f**, rastxx^[m] f agrees with A071673 on [0, m). The proof's `agree` lemma takes an arbitrary `f`; A072643 plays no role. The whole proof is 44 lines.

**Novelty:** No proof is recorded in the entry. However, A071673's own comment says the convergence "seems" to hold, and the result is an immediate consequence of the definition: the transformation is a contraction in the index sense. Reviewers have confirmed easy results that nobody had written down (oeis-a057663, oeis-a329232). They have also rejected near-definitional ones (oeis-a159999 "nothing open is settled"). This one is closer to the latter, because the statement does not depend on the starting sequence at all.

**Predicted verdict: AT RISK (known / trivial).** It could be confirmed with a "trivial" note, but expect it to be discounted.
Links: https://oeis.org/A072768, https://oeis.org/A071673

---

## oeis-a082235: every triangular number except 3, 6, 10 occurs (disproof)

**Catalogued conjecture:** "Conjecture: Every triangular number other than 3, 6 and 10 is a member. (This is a re-arrangement of triangular numbers barring 3,6 and 10)." (Murthy 2003)

**Lean main:** `∀ t, IsTriangular t → 1 < t → t ≠ 3 → t ≠ 6 → t ≠ 10 → t ∈ A082235Set`. The merged file is a **disproof**: every term of A081847 ends in 0, 1, 3, 5, 6 or 8, so the term 2 never occurs and 21 is never a concatenation.

**Fidelity:** Faithful.
- The greedy state machine matches A081847 (1, 5, 5, 28, 50, ...).
- Leaving out 0 and 1 makes the statement *stronger*, so the disproof is not an edge-case exploit.
- No misprint is involved: the conjecture is simply false for infinitely many triangular numbers (21, 28, 45, 78, 91, ...).

**Novelty: already in the source family.** The parent entry A081847 records exactly this: *"From Robert Israel, Dec 30 2018: All terms end in 0, 1, 3, 5, 6 or 8. Triangular numbers that cannot be obtained as concatenation of a(n-1) and a(n) include 1, 3, 6, 10, 21, 28, 45, 78, 91."* That is the same counterexample with the same argument. The direct precedent is oeis-a068132 (known: "the stated (false) claim was already known to be false", via a sister entry).

**Predicted verdict: AT RISK (known),** close to certain.
Links: https://oeis.org/A082235, https://oeis.org/A081847

---

## oeis-a063719: only five Fermat primes ⇒ exactly the 17 listed terms

**Catalogued conjecture:** "If usigma(x) is prime, it must be a Fermat prime. It is conjectured that there are only 5 Fermat primes. If this conjecture is true, this sequence has no more terms." (Wasserman 2002)

**Lean main:** `OnlyFiveFermatPrimes → {n | IsTerm n} = {4, 6, 8, 24, ..., 131072}`, where `IsTerm n := 1 ≤ n ∧ (usigma (n - φ n)).Prime`.

**Fidelity:** Faithful.
- `usigma` (sum of unitary divisors, with `usigma 0 = 0`) and the cototient are correct. The case n = 1 is handled: cototient 0 gives usigma 0, which is not prime.
- The statement asserts set equality, which is slightly stronger than "no more terms", because it also certifies that the 17 listed terms are terms. Good.

**Novelty:** None of substance.
- The comment itself gives the argument. usigma(x) prime forces x = 2^(2^m), so the cototient lies in {2, 4, 16, 256, 65536}. Each cototient value has finitely many preimages (cototient(n) ≥ √n for composite n), and a finite search lists them.
- The Lean proof formalizes that argument plus the finite enumeration.
- Precedents: oeis-a249760 (known, "easily follow" from a recorded comment) and oeis-a219196 (known, Fermat-prime bookkeeping recorded in the entry).

**Predicted verdict: AT RISK (known).**
Links: https://oeis.org/A063719, https://oeis.org/A034448, https://oeis.org/A051953

---

## oeis-a092035: (π/e)² = 12 Σ (−1)^(k+1)/k² cos(√(2k²π²/3 − 4))

**Catalogued conjecture:** "Conjecture: Equals 12*Sum_{k >= 1} ((-1)^(k+1)/k^2) * cos(sqrt(2*k^2*Pi^2/3 - 4)). Cf. A100074." (Bala 2022)

**Lean main:** `(π / e)^2 = 12 * ∑' k : ℕ, ((-1)^k / (k+1)^2) * cos (√(2 (k+1)² π² / 3 − 4))`

**Fidelity:** Correct.
- The index shift k → k+1 turns (−1)^(k+1) into (−1)^k correctly.
- The radicand is positive for every k ≥ 1 (2π²/3 ≈ 6.58 > 4), so the real `sqrt` truncation never fires.
- The series is absolutely summable, so `tsum` is not a junk value.

**Novelty:** Mixed.
- A100074 records the x = 3 case, Σ (−1)^(k+1) cos(√(k²π² − 9))/k² = π²/(12e³), as **proved (Gosper, Ismail & Zhang, "On some strange summation formulas", Illinois J. Math. 37 (1993) 240–277)**.
- Bala's general family, π²/(12e^x) = Σ (−1)^(k+1) cos(√(k²π²x/3 − x²))/k² for 0 ≤ x ≤ 3, is still written "it appears".
- A092035 is the x = 2 instance. Gosper–Ismail–Zhang (and Ismail–Zhang, PAMS 117 (1993), by sampling theorems) prove such sums by sampling and Bessel methods. Whether their general formulas already contain this scaling, with the frequency √(x/3)·π varying alongside the shift x, needs a check of the paper; the web summary I saw only shows the form cos(√(b² + π²n²)).
- The site is also sceptical of "decimal expansion of a constant" identities that are instances of a known family.
- Twin risk: if anyone proves Bala's general A100074 family, this instance is subsumed.
- The proof (408 lines, beta integrals and series interchange) credits no one.

**Predicted verdict: UNCLEAR,** leaning AT RISK (known, as a special case of the Gosper–Ismail–Zhang methods). The x = 2 instance may survive as "routine, no explicit prior proof".
Links: https://oeis.org/A092035, https://oeis.org/A100074, https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-37/issue-2/On-some-strange-summation-formulas/10.1215/ijm/1255987146.pdf, https://www.ams.org/proc/1993-117-03/S0002-9939-1993-1116276-8/

---

## oeis-a244009: 1 − log 2 = 1/(4 − 4/(7 − 12/(10 − ...)))

**Catalogued conjecture:** "Equals 1/(4 - 4/(7 - 12/(10 - ... - 2*n*(n-1)/((3*n+1) - ...)))) (an equivalent continued fraction for 1 - log(2) was conjectured by the Ramanujan machine)." (Bala, Mar 04 2024)

**Lean main:** `Tendsto (fun N => p(N+1)/q(N+1)) atTop (𝓝 (1 − log 2))`, with the convergents built from the fundamental recurrences, a(1) = 1, a(n) = −2n(n−1), b(n) = 3n+1.

**Fidelity:** Correct. Indexing check: q(n+1) = 2^n (n+1)! = Bala's B(n) (4, 24, 192, ...).

**Novelty: proved in the entry's own linked file.** The formula line is not marked as a conjecture; only the Ramanujan Machine's equivalent CF was ever a conjecture. Bala's linked PDF (https://oeis.org/A244009/a244009.pdf, Mar 05 2024) is a "Proposition ... Sketchproof". It uses the series Σ 1/(k(k+1)2^k), A(n) = 2^n (n+1)! Σ_{k≤n} ..., B(n) = 2^n (n+1)! and the shared recurrence u(n) = (3n+1)u(n−1) − 2n(n−1)u(n−2). The 84-line Lean proof (`QP n`: q(n+1) = 2^n (n+1)!, p(n+1) = q(n+1)·s n) is **exactly Bala's sketch**. This is also the "known constant" type of result the site is sceptical of.

**Predicted verdict: AT RISK (known),** close to certain.
Links: https://oeis.org/A244009, https://oeis.org/A244009/a244009.pdf

---

## oeis-a351899: subgroup generated by q is contained in subgroup generated by p

**Catalogued conjecture:** "Conjecture: The prime nondivisors p and q are elements of the reduced residue system consisting of the totatives of k. Assume a triple (k,p,q) which satisfies the definition. If P and Q are the two subgroups generated by p and q respectively and p < q then P >= Q." (Beisel 2022)

**Lean main:** `∀ k p q, Admissible k p q → ∀ j, ∃ i, q^j % k = p^i % k`. Admissible means p < q < k are primes coprime to k and every (p^i q^j) mod k is 1 or divisible by p or q.

**Fidelity:** Faithful, and states the substantive part.
- The first sentence of the conjecture (p, q are totatives) is immediate from "nondivisor", so assuming coprimality is fine.
- "P ≥ Q" is read as containment Q ⊆ P. That is stronger than the order reading |P| ≥ |Q|, so the statement is at least as strong as either reading.
- Nonnegative powers give the whole cyclic subgroup, because the unit group is finite.
- No vacuity: the entry's own example (k = 20, p = 3, q = 7) is admissible.

**Novelty:**
- The entry has no proof.
- Beisel's other conjecture (oeis-a352612) was "known" because thatnealpatel/proofs had a Lean proof. That repository has no file named for A351899 (file-name check only; I did not search the file contents).
- The proof is an elementary descent: every residue of the group generated by p and q is an actual integer p^a q^b < k.
- I know of no literature on this.

**Predicted verdict: LIKELY CONFIRMED** (elementary, "routine", but apparently new).
Links: https://oeis.org/A351899, https://oeis.org/A352612

---

## oeis-a225147: Gladkovskii's continued fraction, −T(0)/(1+2x)

**Catalogued conjecture:** "G.f.: conjecture -T(0)/(1+2*x), where T(k) = 1 - 9*x^2*(k+1)^2/(9*x^2*(k+1)^2 + (1+2*x)^2/T(k+1) ); (continued fraction)." (Gladkovskii, Nov 12 2013)

**Lean main:** `∀ n N, n ≤ 2N → coeff n (gladGF N) = a n`. Here `a` is built from Luschny's Maple `B`-recursion (generalized Eulerian polynomials at x = I), and `gladGF N` is the depth-N convergent with tail 1, encoded as in the merged sibling oeis-a156746.

**Fidelity:**
- The `a` used is the entry's own definition (the Maple program), not the CF or the e.g.f., so there is no circularity.
- The depth convention (n ≤ 2N) is the one reviewers already accepted for oeis-a156201: "depth 3, 6 and 10 agree through n = 7, 13, 21".
- The notes in /home/user/research/notes/oeis-a225147.md say a(0..13) and depth 8 against n ≤ 17 were cross-checked.

**Novelty: twin.**
- The proof header says parts 1, 3 and 4 are "adapted, with the constants 3, 4, 16 changed to 2, 3, 9, from the merged proof of oeis-a156201 by Volkopat".
- The same family has already been solved and confirmed on the site: oeis-a156201 (E_n(1/8)), oeis-a156377 (E_n(1/16)) and oeis-a156746 (E_n(1/20)). The second reviews of those say: "reduces by a binomial (Euler) transform to Stieltjes' classical continued fraction for the secant numbers, so routine". Bala's comment a(n) = −6^n E(n, 1/6) puts A225147 in exactly this family.
- The entry also already contains the e.g.f. −exp(−2x) sech(3x) and the equivalent J-fraction −1/T(0), T(k) = 1 + 2x + 9(k+1)²x²/T(k+1) (Gladkovskii, Sep 2014; not marked as a conjecture), from which the conjectured fraction follows by a standard contraction.
- The genuinely new part (parts 5–7, linking Luschny's Eulerian-polynomial definition to the e.g.f.) is also essentially the content of Luschny's and Bala's formula lines.
- The twin has already been confirmed in this family, but VERIFY.md explicitly lists "a twin of a problem already solved here (... other constants)" as a loophole, and the oeis-a078536 note shows reviewers discounting the later twin.

**Predicted verdict: AT RISK (twin / known-routine).** At best it is confirmed as routine and discounted as a twin.
Links: https://oeis.org/A225147, https://oeis.org/A156201, https://oeis.org/A156377, https://oeis.org/A156746, https://oeis.org/A122045

---

## Ranking: most likely to be confirmed first

1. **oeis-a145053**: faithful (typo read the right way), substantive structural proof, no prior proof found. The sibling A145052 was confirmed.
2. **oeis-a351899**: faithful and stronger than the weaker reading, elementary but apparently new.
3. **mo-456138**: faithful (natural-subtraction loophole checked numerically). Novelty hinges on the unread MO thread.
4. **oeis-a124254**: careful, faithful geometry. Must be checked against Kruskal (2008) and the orchard-problem literature.
5. **oeis-a092035**: faithful. It may be judged a routine instance of Gosper–Ismail–Zhang (1993) sums.
6. **oeis-a225147**: faithful, but a twin of a156201 / a156377 / a156746, with the proof adapted from a156201.
7. **oeis-a072768**: true for every starting sequence, and the fixed point holds by definition. Trivial.
8. **oeis-a059861**: classical (Holt), half-recorded in the entry (Tener 2021).
9. **oeis-a063719**: the argument is in the comment itself, plus a finite search.
10. **oeis-a046363**: the implication's proof is in the remark, and the hypothesis is Helfgott's theorem.
11. **oeis-a060305**: Wall 1960, Theorem 5.
12. **oeis-a244009**: proved in Bala's linked PDF, and the Lean proof is the same argument.
13. **oeis-a082235**: the same counterexample and argument are in A081847 (Robert Israel, 2018).

Summary: 2–4 of the 13 look likely to be confirmed (a145053, a351899, and probably mo-456138 and a124254, subject to the literature checks). About 8 are likely to come back "known", trivial, or twin.
