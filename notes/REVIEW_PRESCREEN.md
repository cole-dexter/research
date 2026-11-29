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

---

## Second batch (27 ids)

Same method as the first batch, also on 2026-11-29: the merged statement and proof header (`upstream/main`), the OEIS JSON, the site record (`/api/problems/<id>`), the calibration verdicts in `content/open_review.json`, and a check of sibling A-numbers in `proofs/`. Proof sizes are line counts of `proofs/<id>.lean`. Proof dates are the last commit on `upstream/main` (`git log -1`, UTC), so they may be merge times rather than submission times.

The same limits apply: no arXiv, MathOverflow or paywalled papers, and no full-text search of the external proof collections.

Calibration precedents that decide many of the verdicts below:
- **Entry's own data refutes the claim** → known: oeis-a327136, oeis-a077627.
- **Finite computation that restates the data or b-file** → flagged as trivial: oeis-a126693.
- **Dickson/Hypothesis-H remark proved by a few lines of algebra** → flagged as trivial: oeis-a277273.
- **Sokal–Zeng S-fraction** → known: oeis-a079641, the sibling of a195204.
- **AlphaProof Nexus proof of A237271 Conjecture 2** → known: oeis-a386993.
- **Only part of a multi-conjecture entry stated** → flagged: oeis-a188571, oeis-a235804.

### oeis-a167509: French number words, a(n) for n ≥ 10 has a repeated letter (43 lines)
- **Statement:** for every n ≥ 10, the least k < 10^6 with `numLetters k = n` has `n < (french k).length`.
- **Fidelity:** faithful. The French spelling rules are careful, and the cut-off at 10^6 is justified because every spelling from 1000 on contains "mille", which has a double l.
- **Novelty:** none. The proof is `decide` over k < 1000 plus the "mille" remark, and the entry's own comment already notes that m and l first appear in "mille". The entry has keyword fini, so this is a finite check of finite data.
- **Predicted verdict: AT RISK (trivial),** following the oeis-a126693 precedent.

### oeis-a372864: k with A372720(k) = 0 form a proper subset of A361098 (258 lines)
- **Statement:** for k > 1, g(k) = 0 implies k ∈ A361098, and some term of A361098 has g ≠ 0.
- **Fidelity:** faithful. `InA361098` matches the entry's own description of A361098 (not a prime power, not squarefree, rad·A053669 < k, k/rad ≥ A119288). Excluding a(1) = 1 is justified.
- **Novelty: twin.** A372972 (g(k) < 0) carries the identical conjecture text. ivillar merged a proof of it at 05:43 on 2026-11-29; ours is from 16:27. Both are the same f(k) ≤ k/rad(k) bookkeeping.
- **Predicted verdict: AT RISK (twin).**

### oeis-a341262: gaps of the complement of the Wythoff ceiling array are {2, 3, 5, 10, 13} (1093 lines)
- **Statement:** the set of consecutive differences of `Nat.nth NotInArray` equals {2, 3, 5, 10, 13}.
- **Fidelity:** faithful. W*(n,k) = F(k+1)⌈nφ⌉ + (n−1)F(k), the set is infinite (forced by the statement), and gap 2 occurs once (1 → 3).
- **Novelty:** the entry has no proof. The proof is a genuine automatic-sequence argument: a fixed point of a 7-letter substitution refining Fibonacci, with all factors of length 14 checked by `decide`.
- **Risks:**
  - It is the companion of our own oeis-a341261, merged 4.5 hours earlier with the same coding ("the same coding as in the proof for A341262"). Expect reviewers to count one of the two as a twin.
  - Kimberling-type Fibonacci-array claims are often settled with Walnut (Shallit and coauthors). A reviewer should search for "Wythoff ceiling array" or A341260 in the Walnut papers.
- **Predicted verdict: LIKELY CONFIRMED,** discounted as a twin of a341261.

### oeis-a228781: Mustonen, minpoly of S2(p) = Σ(−1)^(m−i) C(p,2i+1) x^i for odd primes p (235 lines)
- **Statement:** `minpoly ℚ (S2 p) = mustonen p`, where S2(p) = (Σ_{k≤(p−1)/2} 2 sin(kπ/p))².
- **Fidelity:** faithful. For odd p the distinct chord lengths are exactly 2 sin(kπ/p), the polynomial is monic, and the sign convention matches the example p(5,x) = x² − 10x + 5.
- **Novelty:** classical ingredients.
  - The sum telescopes to cot(π/(2p)), so S2(p) = tan²(((p−1)/2)·π/p).
  - The polynomial Σ(−1)^i C(p,2i+1) y^i has the roots tan²(kπ/p) (the textbook identity behind the Basel-problem proof).
  - Irreducibility is Eisenstein at p.
- No proof is in the entry. Lang's arXiv:1210.1018 and Mustonen's paper should be checked, but the combination is routine.
- **Predicted verdict: LIKELY CONFIRMED (routine),** with some risk of "known (classical)".

### oeis-a293756: prime k-tuple (Dickson) ⇒ a(n) exists for all n (212 lines)
- **Statement:** `KTuple → ∀ n, ∃ k, ω(k) = n ∧ Good k`. KTuple is the standard Dickson conjecture for linear forms c_i m + b_i with c_i ≥ 1 and no fixed prime divisor.
- **Fidelity:** faithful, and Dickson is rendered in its usual form.
- **Proof:** induction k → k·m.
  - The forms are m, (k/d)m + d and dm + k/d for d | k.
  - The forms have no fixed prime divisor. For q ∤ k this is shown by m ≡ −r/k with r a quadratic nonresidue mod q: a form vanishes iff r ≡ d². For q | k it is shown by squarefreeness.
- **Novelty:** Pomerance (2017) stated the implication without proof, and the entry gives none. This is more than the "two lines of algebra" flagged for oeis-a277273, but a reviewer may still call it a routine Dickson argument. The implication is conditional, and Dickson's conjecture is open.
- **Predicted verdict: LIKELY CONFIRMED,** with some risk of "trivial".

### oeis-a291834: records of A252665 are products of the first primes, and 4 | a(n) for n > 1 (399 lines)
- **Statement:** De Vlieger's conjectures 1 and 2. Every record position m has a prime-initial-segment support, and for m ≠ 1, minFac(m)² | m.
- **Fidelity:** faithful. The hedged conjectures 3 and 4 ("generally") are rightly left out. A252665 is the literal count of 5-tuples. The site record's statement field is just the heading "Conjectures based on a(n) < 10^7:".
- **Novelty:**
  - Conjecture 1 is the one-line prime-swap argument, since the count depends only on the prime signature.
  - Conjecture 2 needs a real comparison of factorization counts (exponents (1,e,…) against (2,e−1,…)).
  - No proof is in the entry, and no twin is on the site.
- **Predicted verdict: LIKELY CONFIRMED** (elementary, apparently new).

### oeis-a322286: Erdős AP conjecture ⇒ Σ 1/n over {n : a(n) = r} converges (46 lines)
- **Statement:** `ErdosAPConjecture → ∀ r ≥ 1, Summable (1/n on {a n = r})`.
- **Fidelity:** faithful.
- **Novelty:** none. Four equal values at positions in AP form a weakly increasing 4-AP, so each level set has no 4-AP, and the hypothesis applies directly. That is the whole 46-line proof, and the entry's preceding Szemerédi comment uses the same one-line idea.
- **Predicted verdict: AT RISK (trivial).**

### oeis-a237590: total parts after n stages = total 2-dense divisor sublists (125 lines)
- **Statement:** Σ_{k≤n} sigmaParts k = Σ_{k≤n} blockCount k, with A237271 taken through Hoft's proved characterization.
- **Fidelity:** fine.
- **Novelty: known.** This is the partial-sum version of A237271 Conjecture 2. AlphaProof Nexus proved that conjecture for every n (`oeis_a237271_conjecture_2.lean`), and oeis-a386993 was ruled known on exactly that basis. The proof header says the per-k argument is adapted from the merged a386993 proof. It is also a "partial sums" twin.
- **Predicted verdict: AT RISK (known),** close to certain.

### oeis-a161894: record highly composite numbers c(n), n > 1, lie in A161812 (395 lines)
- **Statement:** `InA161812 (c n)` for n > 1, where c(n) is the HCN at which τ and ω reach new records simultaneously.
- **Fidelity: reinterpreted.** Read literally ("this sequence", i.e. a(n)), the claim is false on the entry's own data: a(3) = 2, a(5) = 12 and a(7) = 72 are not in A161812. The statement moves the claim to c(n). The reading is defensible, but a reviewer may instead rule "the literal claim is refuted by the data" (as for a327136) or call the statement a re-targeted claim.
- **Novelty:** for c(n) the claim is mostly Ramanujan (1915). HCN exponents are non-increasing, and the trailing primes have exponent 1, with only finitely many exceptions (4 and 36). So the "equality occurs" part is classical, apart from small cases.
- **Predicted verdict: AT RISK (misstated / known).**

### oeis-a363321: Farey coincidences, a(n)/|F_n| → 0 (311 lines)
- **Statement:** `Tendsto (a n / A005728 n) atTop (𝓝 0)`, with positions i where F_n(i) = i/(L−1).
- **Fidelity:** faithful. It follows the Mathematica `Range[0,len−1]/(len−1)` and reproduces the data.
- **Novelty:** none recorded, but the argument is short. A coincidence needs i/(L−1) to have reduced denominator ≤ n, so a(n) ≤ n·τ(L−1) = n^{1+o(1)}, against L ~ 3n²/π². The proof uses a τ(N) ≪ N^{1/4} bound (the `pow4_le_16` lemmas).
- **Predicted verdict: LIKELY CONFIRMED (routine),** with some risk of "trivial" (compare oeis-a226224, confirmed as "Trivial").

### oeis-a268317: Fibonacci-rectangle diagonal, row sums F(n+2)−1, half-voids differences C(F(n+1),2) (185 lines)
- **Statement:** conjectures (iii) and (iv), for both triangles A268317 and A268318.
- **Fidelity:** faithful (open-interior cell reading, checked against the data).
- **Novelty: twin and classical.**
  - A268318 carries the identical (iii)/(iv) comment. Aryan-Poonacha merged a proof at 15:21 on 2026-11-29; ours is from 15:41.
  - The content is the textbook count: the diagonal of an a×b grid meets a + b − gcd(a,b) cells, and gcd(F(n),F(n+1)) = 1.
- **Predicted verdict: AT RISK (twin / known).**

### oeis-a220672: Lang's Chebyshev generalization of Melham, fifth powers (m = 2) (221 lines)
- **Statement:** for each n ≥ 1 there is h ∈ ℤ[X] with deg h = 3n, H(2,n,x²) = h(x²) − 3z + 8z² + 4z³, and h(−1) = −14.
- **Fidelity:** faithful, and the side claim h(i²) = −14 is included. It is computed in `RatFunc ℚ` with Mathlib's Chebyshev S.
- **Novelty:** for fixed m = 2 this is a closed-form identity proved by induction, which is routine (the `DC` recurrence plus an invariant). Related merged work: oeis-a217475 (Melham's Fibonacci polynomials, weizj99, earlier the same day) is the x = i specialization. That is a sibling, not an identical claim. Melham-type conjectures for Fibonacci and Lucas numbers were attacked in the literature (Ozeki, Prodinger, Wang–Zhang); whether their Lucas-sequence methods cover Lang's Chebyshev form needs a check.
- **Predicted verdict: UNCLEAR,** leaning confirmed as routine.

### oeis-a358654: Kurkov's rewrite conjecture, rewrite(A247648(n)) = a(n) (484 lines)
- **Statement:** the first conjecture only.
- **Fidelity: partial.** The site record also lists the second conjecture, a(n) = A348366(A343152(n)), which is not stated. That matches the oeis-a188571 and oeis-a235804 flags.
- **Novelty: twin.** A353654 carries the parallel rewrite conjecture (rewrite of 2·A247648(n−1)+1 = A353654(n) without trailing zeros). It was merged at 03:28 the same day, and a358654 is A025480 composed with A353654, so the claims are a step apart.
- **Predicted verdict: AT RISK (twin / partial).**

### oeis-a341261: twice-occurring numbers of the Wythoff ceiling array, gaps {3, 5, 10, 13} (1166 lines)
- **Statement:** `{a(i+1) − a(i)} = {3, 5, 10, 13}`, where a lists the m with occ m = 2.
- **Fidelity:** faithful.
  - occ counts over [1,m]², which is justified because W ≥ n and W ≥ k.
  - The entry's preceding assertion "no term occurs more than twice" is not in `main`. It is stated as a fact, not as the conjecture, and the proof outline establishes it anyway.
- **Novelty:** the same genuine substitution argument as a341262. Of the pair this is the earlier proof (11:46), so it is the one less exposed to the twin discount. The same Walnut and Shallit literature caveat applies.
- **Predicted verdict: LIKELY CONFIRMED.**

### oeis-a385591: Hypothesis H ⇒ four polynomials prime infinitely often, and the sequence is infinite (151 lines)
- **Statement:** `GenBunyakovsky → (infinitely many j) ∧ Set.Infinite S`.
- **Fidelity:** faithful.
- **Novelty:** none. With k = 35j+31: k−1 = 5(7j+6), k²+k+1 = 1225j²+2205j+993, k+1 = 35j+32, and k²−k+1 = 7(175j²+305j+133). Israel's remark is exactly this argument, and the rest is irreducibility and admissibility checks.
- **Predicted verdict: AT RISK (trivial),** following the oeis-a277273 precedent.

### oeis-a392135: 5-adic valuation of A391956, Smeets' self-similarity formula (196 lines)
- **Statement:** both formulas. The where-clause is corrected to a(j·5^m) = j·a(5^m), the literal form fails at a(5) = 9 ≠ a(1) = 0, and the docstring says so.
- **Fidelity:** good, with the honest correction. A391956 is taken through Kotesovec's product formula Π k^(4k−2n−1), which is a formula line, not a conjecture.
- **Novelty: twin.** oeis-a392136 (exponent of 7, the identical formula with 7 in place of 5) was merged by ivillar at 04:53; ours is from 14:55. That is exactly the "other base" twin of VERIFY.md §3. With the product formula, the valuation sum is routine anyway.
- **Predicted verdict: AT RISK (twin).**

### oeis-a054394: Mathar's Motzkin-substitution g.f. (364 lines)
- **Statement:** A(x)·D(z) = D(z) + z(1 − 2z + z² − z³), with z = xM(x).
- **Fidelity: program as definition.** a(n) is the top-left entry of M_n^n for the production matrix of the entry's Mathematica program, not the permutation class. oeis-a054393's statement carries an explicit "REVIEW FLAG: program used as definition" for the same family.
- **Novelty:** the family's generating functions come from Barcucci et al. (Discrete Math. 217, 2000), the paper the entry is from, and the a054391 statement cites a Mansour–Shattuck g.f. for its member. If the paper gives f_h(x) in closed form, Mathar's form follows by algebra. A reviewer must check the paper. Family siblings are already proved on the site (a054393 earlier the same day, a054391).
- **Predicted verdict: AT RISK (known / definition).**

### oeis-a369802: Eytzinger inversion count, a(n) = (A261692(n) − n)/2 (199 lines)
- **Statement:** 2a(n) + n = A261692(n), with A261692 = partial sums of A261693.
- **Fidelity:** faithful.
  - The A261693 recursion (2k−1 at powers of 2, otherwise the previous count minus 2) is a transcription of the CA rules in A261692's comments.
  - I checked the partial sums 1, 4, 5, 12, 17, 20, 21 against the data.
  - The in-order traversal correctly models the layout.
- **Novelty:** the entry has no proof, and there is no twin on the site. The proof is a clean recursive inversion count (`inv_insert`).
- **Predicted verdict: LIKELY CONFIRMED** (routine but new).

### oeis-a365093: a(m+n) ≤ a(m)·a(n), disproof at m = n = 14 (204 lines)
- **Statement:** the conjecture. The proof is `OMA.disproof`, a certificate that a(28) > 2209 = a(14)².
- **Fidelity:** faithful, and no misprint is exploited.
- **Novelty: refuted by the entry's own DATA.** The DATA (offset 2) lists a(14) = 47 and a(28) = 2447 > 47². The disproof only certifies two listed terms. This is the oeis-a327136 / oeis-a077627 pattern ("the entry's own data already refutes it").
- **Predicted verdict: AT RISK (known),** close to certain.

### oeis-a308605: every value of A030057 is a value of A308605 (255 lines)
- **Statement:** ∀ n ≥ 1, ∃ m ≥ 1 with A308605(m) = A030057(n).
- **Fidelity:** faithful. "A supersequence of A030058" means that the values of A030057 are among the values of A308605.
- **Novelty:** routine.
  - For practical m, A308605(m) = σ(m) + 1, which is Marcus's comment in A030057.
  - For non-practical n, Stewart's structure theorem (1954) gives A030057(n) = σ(m) + 1 for the largest practical "prefix" m of n.
  - So the result is a short consequence of the classical characterization of practical numbers. The proof (`Practical`, `sig_mul_pow`) follows that route.
- oeis-a030057 (Coleman's conjecture) is a different claim.
- **Predicted verdict: UNCLEAR,** leaning confirmed-routine, with some risk of "known (Stewart)".

### oeis-a195204: Bala's S-fraction for (e^z/(2−e^z))^x (212 lines)
- **Statement:** the depth-(n+1) S-fraction coefficient equals P_n(x), with α_{2k+1} = 2(x+k) and α_{2k} = k.
- **Fidelity:** faithful.
- **Novelty: known.** P_n(x) = 2^n F_n(x, 1/2), where F_n(x,y) = Σ S(n,k)(y−1)^(n−k) x^(k) is the polynomial of Stieltjes' classical S-fraction, α_{2k−1} = x+k−1 and α_{2k} = ky (Sokal–Zeng, arXiv:2003.08192, Thm 2.1). With y = 1/2 and z → 2z this gives exactly Bala's coefficients. The sibling oeis-a079641 (the y = 2 case) was already ruled known on this basis.
- **Predicted verdict: AT RISK (known),** close to certain.

### oeis-a387331: a(n) > 0 for n ≤ 2000 with 8 ∤ n (2296 lines)
- **Statement:** a finite claim.
- **Fidelity:** faithful.
- **Novelty:** none. The entry reports exactly this computation, and Cadena-Urzúa's b-file lists a(1..2000). The proof is a kernel certificate.
- **Predicted verdict: AT RISK (known / trivial),** following the oeis-a126693 precedent.

### oeis-a296361: Barker's g.f. and recurrence for monohedral disk tilings (341 lines)
- **Statement:** both of Barker's claims, with a(n) defined by Howroyd's necklace formula a(n) = 2Σ_{i≤6} U(i, n(6−i)) and the PARI program.
- **Fidelity: defined by a formula.** The tilings themselves (Haddley–Worsley) are never modelled. Howroyd's formula is a formula line, not marked as a conjecture, so this is not the circular loophole. But from it the rational g.f. is mechanical: each U(i, ·) is a quasi-polynomial in n. Reviewers flagged oeis-a124352 (agent-written definition) and oeis-a235804 ("immediate from the defining formula").
- **Predicted verdict: AT RISK (trivial / definition).**

### oeis-a239275: Curtz, a(n) = numerator of the binomial transform of A157779/(A001897 interleaved with 1) (212 lines)
- **Statement:** a(n) = num(Σ C(n,k)·A157779(k)/d(k)).
- **Fidelity:** faithful.
- **Novelty:** routine.
  - A157779(k)/d(k) = 2^k B_k(1/2), with the powers of 2 cancelling by von Staudt–Clausen.
  - Σ C(n,k) 2^k B_k(1/2) = 2^n B_n(1) is the addition formula.
  - The entry already records the related binomial-transform facts and Luschny's "2^n B(n, x/2+1/2) at x = 1". This is the Curtz pattern reviewers usually discount.
- **Predicted verdict: AT RISK (trivial).**

### oeis-a205573: Jeffery's Conjecture 1, M(n,j) = C(j, ⌊j/2⌋) for j ≤ 2n+1 (188 lines)
- **Statement:** that claim plus pointwise row convergence.
- **Fidelity: partial.** The site record lists Conjectures 1, 2 and 3; 2 (row g.f.s) and 3 (column g.f.s) are not stated, and the docstring admits it.
- **Novelty: known and trivial.** A001405 already records (Adamson 2011, corrected 2012) that a(n) = (M^n)_{1,1} for the tridiagonal matrix with a single 1 on the diagonal. B_n is its (n+1)×(n+1) truncation, and closed walks of length ≤ 2n+1 never reach the cut.
- **Predicted verdict: AT RISK (known / partial).**

### oeis-a371195: Parekh et al., #{nonsingular Weierstrass equations over F_q} = q^5 − q^4 (238 lines)
- **Statement:** for every finite field F, `Nat.card {W // W.IsElliptic} = q^5 − q^4`.
- **Fidelity:** faithful. Equations are counted, not curves, and nonsingular means Δ ≠ 0. This holds in every characteristic, including 2 and 3.
- **Novelty:** classical.
  - The proof's bijection (a singular equation ↔ its unique singular point and a₁, a₂, giving q⁴ singular equations) is elementary.
  - The count also follows from the mass formula: the transformation group has order (q−1)q³, and Σ_E 1/#Aut(E) = q.
  - Both are standard in the point-counting literature (e.g. Howe 1993, Lenstra 1987 for short forms).
- **Predicted verdict: AT RISK (known).**

### oeis-a328196: Sloane's formulas for the first differences of A328190 (316 lines)
- **Statement:**
  - A lexicographically earliest admissible sequence exists.
  - For every such f, the four formulas for f(n+1) − f(n) hold, with Sloane's offsets and ranges.
- **Fidelity:** good, with one point to explain.
  - `Admissible` also requires the first differences to be pairwise distinct. The OEIS name does not say this, but without it the earliest sequence would begin 1, 3, 5, not 1, 3, 7. The docstring argues this, and the check against 20000 terms backs it.
  - The binary condition "ends in an odd number of 0's" is rendered as Odd(v₂(t)).
- **Novelty:** strong. Sloane wrote in A328190 (Nov 2019) that S satisfies the constraints but "this is not yet a proof that S IS the lexicographically earliest such sequence". The proof supplies exactly that minimality (`cover`, `minimal`, `S_min`, `uniq`). It also settles the parallel A328190 conjecture, which has no proof on the site.
- **Predicted verdict: LIKELY CONFIRMED.** This is the strongest of both batches.

---

## Combined ranking across both batches (most likely to be confirmed)

1. **oeis-a328196**: proves the lexicographic minimality that Sloane explicitly said was missing (A328190, Nov 2019), so it settles a named open conjecture with a real argument.
2. **oeis-a341261**: Kimberling's gap conjecture for the Wythoff ceiling array, proved by a substitution-coding argument and the first of our two Wythoff proofs. The reviewer needs to rule out a Walnut-era prior proof.
3. **oeis-a145053**: faithful (the typo is read the right way), a substantive structural proof, and the sibling A145052 is already confirmed.
4. **oeis-a291834**: De Vlieger's conjectures 1 and 2 on the record positions of A252665. Faithful, elementary but new, and the hedged conjectures 3 and 4 are rightly left out.
5. **oeis-a293756**: Pomerance's unproved remark (k-tuple ⇒ infinite), done with a genuine admissibility argument (quadratic nonresidue choice). The reviewer must accept that it is more than a "Dickson remark".
6. **oeis-a351899**: faithful and stronger than the weaker reading, elementary, and no prior proof is known.
7. **oeis-a369802**: faithful (the CA rule is transcribed, the data checked), no prior proof, and no twin.
8. **mo-456138**: faithful (the natural-subtraction loophole was checked numerically). It depends on nobody in the unread MO thread having already given the bijection.

Next in line: a341262 (sound, but a twin of our own a341261), a124254 (Kruskal 2008 check), a363321 and a228781 (both confirmable as "routine", but short classical arguments), a220672 and a308605 (UNCLEAR).

**Summary for batch 2:**
- 8 of 27 are rated LIKELY CONFIRMED: a328196, a341261, a291834, a293756 and a369802, which are the strong ones; a341262, which is twin-discounted; and a363321 and a228781, which are routine and could be called trivial or classical.
- 2 are UNCLEAR: a220672 and a308605.
- 17 are likely to come back as known, trivial, twin or partial:
  - **Twins of earlier proofs by other users the same day:** a372864, a392135, a268317, a358654.
  - **Known:** a237590 (AlphaProof Nexus), a195204 (Sokal–Zeng), a365093 (refuted by its own data), a371195 (classical count), a161894 (Ramanujan, plus a reinterpreted claim), a054394 (Barcucci et al., plus a program used as definition).
  - **Trivial or finite:** a322286, a385591, a387331, a167509, a239275, a296361.
  - **Partial and known:** a205573.

Across both batches, the confirmable core is roughly 10 of 40.
