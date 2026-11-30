# Prior-art search for seven pending ids (a328196, a341261, a145053, a291834, a351899, a369802, mo-456138)

**Date:** 2026-11-30. **Scope:** read-only. I posted nothing, committed nothing and deleted nothing.

**What I searched:**
- **OEIS** (JSON API): each entry, its cross-referenced entries, the entries that cite it, and the revision history where it matters.
- **arXiv:** the export API, abstract pages, and the PDFs and ancillary files of the hits most likely to matter, searched for the A-numbers.
- **Zenodo** (records API): this was not in the brief, but Zenodo is where recent AI-assisted OEIS proofs get deposited. I searched every Zenodo record matching "OEIS" (1312 records, metadata and description only), all 512 records by Ma & Zhang, and all 89 by Blanco Gómez.

**What I did not search:**
- **MathOverflow**, including the mo-456138 thread. The site is unreachable. A try through the StackExchange API and the Wayback Machine was refused by the session's permission classifier, and I did not try another route.
- **Paywalled journals:** Fibonacci Quarterly, JIS, Integers and others.
- **Google Scholar.**
- **GitHub Lean libraries:** the contents of thatnealpatel/proofs and trureturing, and the formal-conjectures solutions. The earlier pre-screen only checked their file names.
- **The full text of Zenodo PDFs**, apart from the one hit below.
- **The arXiv full-text search page** returned no parseable results, so I relied on the API (titles, abstracts, authors and comments).

**What a negative arXiv result covers:** arXiv's API matches titles, abstracts, authors and comments, not full text. "0 hits" therefore means no metadata match. For the closest hits I grepped the full PDF text for the A-numbers.

---

## 1. oeis-a328196: minimality of Sloane's S for A328190 / A328196

**OEIS findings:**
- **A328196:** last edited 2022-01-22, a formatting change by Jon E. Schoenfield. No links except Kagey's b-file. The conjecture (Sloane, Nov 05 2019) is still marked "Conjecture".
- **A328190:** last edited 2021-01-01; the last substantive comment is John Keith's substitution rule of Dec 31 2020. Sloane's Nov 06 2019 comment still ends: "But this is not yet a proof that S IS the lexicographically earliest such sequence." Its only link is Kagey's b-file.
- **Entries that cite A328190 or A328196:**
  - A327460, A328982, A328983, A328984 and A328985: none adds a proof.
  - A328979 (the underlying morphic word): edited 2026-11-01, but the edit was a global name fix by Sean A. Irvine. Its "Theorem" (that a(n) = 1 iff n−1 ends in an odd number of 0's) is proved via Dekking's comments in A284948. That theorem concerns the word, not the minimality of A328190.
  - A297469 and A298468 (Kimberling's complementary equations, with Sloane's parallel conjectures): still conjectures, last edited 2022-01-22.

**arXiv searches** (8 of the 11 queries returned hits; 22 distinct hits examined):
- `all:%22lexicographically+earliest%22+AND+all:differences` (1 hit): 2408.03434, Dougherty-Bliss and Ter-Saakov, the comma sequence. Not relevant.
- `all:%22lexicographically+earliest%22+AND+all:sloane` (2 hits):
  - 1805.10343, Sloane's OEIS survey (2018). It predates the conjecture.
  - 2209.04108, Binary Two-Up sequence. Not relevant.
- `all:sequence+AND+all:%22first+differences%22+AND+all:disjoint` (0 hits).
- `all:kagey+AND+all:sequence` (2 hits): 2410.04728 (Ron Graham's sequence) and 2606.26140 (Escher's cubes). Not relevant.
- `all:%22complementary+equations%22` (6 hits): all off-topic. The only number-theory hit is 0901.4683 (Larsson, m-Wythoff Nim).
- `all:%22first+differences%22+AND+all:%22no+values+in+common%22` (0 hits).
- `all:hofstadter+AND+all:%22figure-figure%22` (1 hit): 1404.1791 (Jubin, asymptotics). Not relevant.
- `au:dekking+AND+all:sequence` (17 hits): I examined all titles. I grepped three PDFs for A328190, A328196, A297469, A298468 and A328979, with no matches:
  - 1809.03424 (Allouche and Dekking, complementary triples);
  - 1909.13208 (morphic words and Beatty sequences);
  - 2001.08915 (Kimberling's filling permutations).
- `all:%22lexicographically+least%22+AND+all:morphism` (6 hits): squarefree-word and power-avoidance papers. Not relevant.
- `all:%22lexicographically+earliest%22+AND+all:sequence` (3 hits): repeats of the hits above.
- `au:sloane_n` (80 hits; I listed the first 60 titles). I grepped the post-2019 surveys 2105.05111, 2301.03149 and 2004.14000 for A32819x and A328979, with no matches.
- `all:A328190` and `all:A328196`: 0 hits each.

**Zenodo:** "328190", "328196" and `OEIS AND "first differences" AND lexicographically` gave 0 relevant records. Searching the 1312 OEIS records for A328190 or A328196 gave nothing.

**Verdict: NO PRIOR PROOF FOUND.** The OEIS still records the minimality as open. I found no arXiv or Zenodo item on it. Not searched: MathOverflow, the OEIS SeqFan mailing-list archive, journals and GitHub.

---

## 2. oeis-a341261: twice-occurring numbers in the Wythoff ceiling array, gaps {3, 5, 10, 13}

**OEIS findings:**
- **A341261:** created 2021-02-13, revision 4, and never edited since. No links.
- **A341260** (the array): last edited 2021-02-13. No links.
- **A341262:** the only later edit (2021-12-24, Schoenfield) changed "c.f." to "cf.".
- No other entry cites these three.

**arXiv searches** (11 queries, 17 distinct hits examined):
- `all:wythoff+AND+all:walnut` (4 hits):
  - 2610.04842: Ashburn, "Proofs of some OEIS conjectures on Wythoff sums, Fibonacci and Lucas words", Oct 2026. This is the closest in kind: Walnut proofs of Kimberling's Wythoff conjectures. Its abstract lists A259598, A333308/9, A383423–7, A285383 and A003250. **A341260/1/2 do not appear in the abstract, the PDF text or the ancillary file `walnut_proofs.txt` (65 lines), all of which I grepped.**
  - 2512.11601 (Renard and Rigo, Wythoff game variants). Not relevant.
  - 2503.04122 (Bosma et al., "Using Walnut to solve problems from the OEIS"). The PDF does not mention A3412xx or a ceiling array.
  - 2006.04177 (Shallit, sumsets of Wythoff sequences). The PDF does not mention them either.
- `all:%22wythoff+array%22+AND+all:ceiling` (0 hits).
- `all:kimberling+AND+all:wythoff` (3 hits):
  - 0901.4683 (Larsson). Not relevant.
  - 2610.05776 (Ashburn, three conjectures of Kimberling on ⌊kφ^n⌋, A128440/A358359). A different array.
  - 2610.04842 again.
- `all:%22wythoff+array%22` (8 hits):
  - 2502.03312: Shallit, "An 'Experimental Mathematics' Approach to Stolarsky Interspersions via Automata Theory" (2025). It covers the Wythoff and dual Wythoff arrays and Kimberling's questions from 1994. **The PDF does not mention A341260 or the ceiling array**; the only A-numbers in it are A035513 and A380835.
  - 2405.18128 (Macfarlane, fibbinary numbers and the Wythoff array). The PDF does not mention the ceiling array.
  - cs/0410013, 2211.01410, 1406.4293, 1303.7466, 2207.11200 and 2406.19391. Not relevant.
- `au:shallit+AND+all:wythoff` (3 hits): 2006.04177, 2502.03312 and 2103.10904 (Frobenius numbers). Not relevant.
- `all:kimberling+AND+all:conjectures+AND+all:fibonacci` (1 hit) and `all:walnut+AND+all:OEIS+AND+all:conjectures` (1 hit): both are 2610.04842 again.
- `all:wythoff+AND+all:OEIS` (3 hits): repeats of 2503.04122 and the two Ashburn papers.
- `all:%22Fibonacci-automatic%22+AND+all:array` (0 hits).
- `all:A341261` and `all:A341260`: 0 hits each.

**Zenodo:**
- "341261", "341262" and `"Wythoff ceiling"` returned only irrelevant records (botany and ornithology).
- `Wythoff AND Kimberling` and `OEIS AND Wythoff` returned only Ashburn's two deposits (zenodo 23124804 and 23124897), which are the same papers as above.

**Verdict: NO PRIOR PROOF FOUND, with a caveat:**
- This is exactly the kind of statement Walnut decides in minutes, since the array is Fibonacci-synchronized.
- Active Walnut provers (Shallit; Bosma–Fokkink et al.; Ashburn in Oct 2026) work right next to it.
- I found no item that treats A341260/1/2.
- A Walnut proof might exist in Shallit's books or papers (not arXiv-indexed by A-number), in the Walnut GitHub repository, or in a mailing-list post. None of these were searched.

---

## 3. oeis-a145053: n×n arrays with every 3×3 block summing to 2; Corneth's 48·9^(k−1) second differences

**OEIS findings:**
- Revision 9, last edited 2015-04-19, when Corneth's comment was added.
- No links, no formula and no references.
- No other entry cites A145053.

**arXiv searches** (13 queries, about 30 hits examined; most queries returned 0):
- `all:hardin+AND+all:arrays+AND+all:subblock` (0 hits).
- `all:%22nonnegative+integer+arrays%22+AND+all:%22every+3x3%22` (0 hits).
- `all:arrays+AND+all:%223+x+3%22+AND+all:%22summing+to%22` (0 hits).
- `all:%22integer+matrices%22+AND+all:%22consecutive+submatrices%22+AND+all:sum` (0 hits).
- `all:%22subblock+sums%22` (0 hits).
- `all:%22transfer+matrix%22+AND+all:%22all+3x3%22` (0 hits).
- `all:%22contiguous+submatrices%22+AND+all:sum` (1 hit): 2004.09643 (Fourier submatrices). Not relevant.
- `all:arrays+AND+all:%22subarray+sums%22+AND+all:equal` (0 hits).
- `all:hardin+AND+all:OEIS+AND+all:conjecture` (1 hit): 2309.00487, Dougherty-Bliss and Kauers, "Hardinian Arrays" (king-move arrays). A different Hardin family; the PDF does not mention A14505x or 3×3 blocks.
- `all:%22k+x+k%22+AND+all:%22blocks%22+AND+all:%22same+sum%22` (0 hits).
- `all:%22constant+sum%22+AND+all:submatrices+AND+all:counting` (0 hits).
- `au:kauers+AND+all:OEIS` (7 hits): I grepped 2303.02793 (Kauers and Koutschan, D-finite sequences in the OEIS) for A14505x, with no match. The others are not relevant.
- `all:hardin+AND+all:arrays` (27 hits, mostly IceCube and other physics papers). One relevant paper, 2410.07435 (balanced 0-1 matrices), is a different problem.
- `all:A145053`: 0 hits.

**Zenodo:**
- "145053", `Hardin AND subblock`, `"every 3 X 3"`, `Hardin AND "second differences"` and `Corneth AND Hardin` gave no relevant hits.
- Ma & Zhang have deposited many proofs of Hardin conjectures in Nov 2026: constant-stress arrays (A235281, A235280/310/319), king strips, trace arrays, A202330, A203980, A233156 and others. **None concerns A145052/A145053 or 3×3 block sums.** I checked all 512 of their titles and descriptions.

**Verdict: NO PRIOR PROOF FOUND.** The one caveat is that Ma & Zhang are working through Hardin's array families right now, so a reviewer should re-check Zenodo just before deciding. Not searched: MathOverflow, journals and GitHub.

---

## 4. oeis-a291834: De Vlieger's conjectures 1 and 2 on record positions of A252665

**OEIS findings:**
- **A291834:** revision 8, last edited 2017-09-03, the day it was created. Its links are De Vlieger's b-file and nothing else.
- **A252665:** last substantive edit 2018-12-26. The 2026-03-18 edit was a global Mathematica-label change. Its links are a b-file and De Vlieger's a-file "Records and first positions of records", which I read: it is a data table, not a proof.
- **Sibling A291928** (records of A218320, 4 factors) has a comment "Subsequence of A025487". That is an unproved statement of the analogous product-of-primorials property for the 4-factor count, so it is not prior art for our statement. It shows that the same pattern is asserted elsewhere.
- **A033833** (highly factorable numbers) links Canfield, Erdős and Pomerance (1983) and J. K. Kim (1998). These are classical treatments of records of the unordered-factorization count. They are not about the 5-factor count and are not on arXiv; I did not read them.

**arXiv searches** (10 queries, 24 hits examined):
- `all:%22ordered+factorizations%22+AND+all:records` (2 hits, both irrelevant).
- `all:%22unordered+factorizations%22+AND+all:%22highly+composite%22` (0 hits).
- `all:%22multiplicative+partitions%22+AND+all:%22record%22` (0 hits).
- `all:%22factorizations+into+k+factors%22` (3 hits):
  - 1610.04826 (Sprittulla, ordered k-factorizations). Not about records.
  - 2611.18194 (Möbius function of factorizations). Not relevant.
  - 2310.19259 (graph factors). Not relevant.
- `all:%22number+of+factorizations%22+AND+all:%22prime+signature%22+AND+all:maximal` (0 hits).
- `all:%22de+vlieger%22+AND+all:records` (0 hits).
- `all:%22highly+factorable%22` (1 hit, physics).
- `all:%22factorisatio+numerorum%22` (2 hits):
  - 0807.0986 (Luca, Mukhopadhyay and Srinivas) and math/0505352 (Klazar and Luca, maximal order). Both are about growth rates, not the shape of record positions.
- `all:factorizations+AND+all:%22five+factors%22` (114 hits; the first 20 were all finance or psychology "five-factor model"). Not relevant.
- `all:%22multiplicative+partition%22+AND+all:%22prime+signature%22` (0 hits).
- `all:A291834` and `all:A252665`: 0 hits each.

**Zenodo:** "291834" and "252665" returned irrelevant records. `OEIS AND "De Vlieger"` returned one irrelevant record. Nothing in the 1312 OEIS records matched.

**Verdict: NO PRIOR PROOF FOUND.** A reviewer may still discount it on two grounds:
- Conjecture 1 is the standard prime-swap argument, the same idea as for highly composite numbers (Ramanujan 1915) and highly factorable numbers (Canfield–Erdős–Pomerance 1983). It may be judged "classical or trivial" rather than "known".
- I did not read the 1983 and 1998 papers. If they prove the analogous statements for the general factorization count, a reviewer may treat that as close prior art for the method, but not for A252665 itself.

---

## 5. oeis-a351899: Beisel's subgroup-containment conjecture

**OEIS findings:**
- Revision 58. The edits from 2026-02-24 to 2026-05-15 (Chai Wah Wu, approved by De Vlieger, Spezia and Irvine) only replaced the b-file. I read the history entries #49 to #58.
- The conjecture is still worded as "Conjecture"; there is no proof or link beyond the b-file.
- **Cross-reference A306746** (Beisel's Goldbug numbers) links Bożek, arXiv:1909.09900. I grepped its PDF for subgroup, p^i q^j and "mod k": nothing relevant.
- An OEIS full-text search for "Beisel" listed 10 entries. A352612 and A352587 are Beisel's other Goldbach-related entries; none proves this conjecture.

**arXiv searches** (11 queries, 31 hits examined):
- `all:beisel` (4 hits): all quantum-software papers by Martin Beisel. Not relevant.
- `all:%22multiplicative+subgroup%22+AND+all:%22generated+by+two+primes%22` (0 hits).
- `all:%22residues+of%22+AND+all:%22p%5Ei+q%5Ej%22` (0 hits).
- `all:%22S-units%22+AND+all:%22modulo+k%22+AND+all:%22divisible+by+p%22` (0 hits).
- `all:%22smooth+numbers%22+AND+all:%22residue+classes%22+AND+all:%22two+primes%22` (0 hits).
- `all:%22totatives%22` (1208 hits because of stemming to "tot"; I read the top 20):
  - 2403.00760 (Chai Wah Wu, totatives and Faulhaber) and 2609.13852 (prime and nonprime totatives) are about totatives but not subgroups.
  - The rest are physics.
- `all:%22prime+nondivisors%22` (0 hits).
- `all:A351899` (0 hits).
- `all:%22subgroup+generated+by%22+AND+all:%22p+and+q%22+AND+all:%22modulo+n%22+AND+all:primes` (0 hits).
- `all:goldbach+AND+all:%22factorization+graphs%22` (1 hit): 1909.09900 (Bożek). Not relevant; see above.
- `all:goldbug` (1 hit): math/0501497 (Kleber, quasirandom walks). Not relevant.

**Zenodo:** "351899", `OEIS AND Beisel` and `OEIS AND "subgroup" AND primes` returned nothing relevant.

**Verdict: NO PRIOR PROOF FOUND.** The site's earlier "known" verdict on Beisel's other conjecture (A352612) rested on a Lean file in thatnealpatel/proofs. **I did not search that repository's contents** (only its file names were checked before), so it remains the most likely place for a hit.

---

## 6. oeis-a369802: Eytzinger inversion count, 2a(n) + n = A261692(n)

**OEIS findings:**
- Last edited 2024-09-02. The history (rev. 20–29, Feb 2024) shows why the formula is labelled a conjecture:
  - Clavijo submitted it as a formula.
  - Kevin Ryde asked: "That formula is with proof?"
  - Clavijo replied: "Sorry I don't have a formal proof, I just did an exaustive comparison."
  - Sloane relabelled it: "Then it has to be stated as a conjecture."
- No later OEIS edit records a proof. The A261692/A261693 entries have no relevant updates; A261693 has a Chebyshev-product comment by W. Lang (2019).
- The links are Slotin's algorithmica page (no mention of inversions; I checked) and, in A375825, Khuong–Morin arXiv:1509.05053 and Flamich et al. arXiv:2201.12857.
- The sibling entries A368783, A370006 and A375469 contain no proof.

**arXiv searches** (12 queries, 18 hits examined):
- `all:eytzinger` (2 hits):
  - 1509.05053 (Khuong and Morin, array layouts). The PDF never uses the word "inversion".
  - 2309.00946 (learned sorted dictionaries). Not relevant.
- `all:eytzinger+AND+all:inversions` (0 hits).
- `all:%22breadth-first%22+AND+all:%22in-order%22+AND+all:inversions` (4 hits, all irrelevant).
- `all:%22complete+binary+tree%22+AND+all:%22inversion+number%22` (0 hits).
- `all:%22level+order%22+AND+all:permutation+AND+all:inversions+AND+all:%22binary+search+tree%22` (0 hits).
- `all:%22bit-reversal+permutation%22+AND+all:inversions` (0 hits).
- `all:%22implicit+search+tree%22+AND+all:layout` (0 hits).
- `all:%22BFS+layout%22+AND+all:sorted` (1 hit): 1509.05053 again.
- `all:%22van+emde+boas+layout%22+AND+all:permutation+AND+all:%22in-place%22` (0 hits).
- `all:%22implicit+search+tree+layouts%22` (0 hits).
- `au:berney+AND+au:sitchinava` (1 hit, a GPU priority queue). Not relevant.
- `all:%22level-order%22+AND+all:%22inversions%22` (10 hits, all physics).
- `all:A369802` and `all:A261692`: 0 hits each.

**Zenodo: PRIOR PROOF FOUND.**
- **Tomer Haver, "A proof of the identity in OEIS A369802"**, Zenodo record 22996908, doi:10.5281/zenodo.22996908, published 2026-09-27. Files: A369802-paper.pdf and a zip with LaTeX, a proof note, JavaScript verification and a report covering n ≤ 4096.
- The abstract says: "An elementary insertion argument proves B(n) = 2I(n) + n for every n ≥ 0, establishing the identity conjectured in OEIS A369802."
- Theorem 2 of the PDF reads: "For every integer n ≥ 0, A369802(n) = (A261692(n) − n)/2."
- The proof:
  - Lemma 1: the last vertex has inorder label 2t + 1, where n = 2^h + t.
  - Hence I(n) − I(n−1) = 2^h − t − 1.
  - This is compared with the cellular-automaton increment 2^(h+1) − 1 − 2t.
- It also gives a closed form (Corollary 3) and credits Hwang, Janson and Tsai (arXiv:2210.10968, Example 5.4 and Table 8) with an equivalent closed form for A261692.
- **How close it is:** it is the same statement, proved for all n by essentially the same argument as our Lean proof (our `inv_insert` lemma: appending the largest remaining element adds a fixed number of inversions). It is dated two months before our submission. It is an informal proof (the description says "This work does not include a Lean formalization") with AI assistance (OpenAI Codex), and it is not peer-reviewed.
- Under a "was it already proved" rule this makes a369802 **known**. The only remaining novelty is the first machine-checked proof.

**Verdict: PRIOR PROOF FOUND** (Haver, Zenodo 22996908, 2026-09-27).

---

## 7. mo-456138: b(p(n)) = 2^(n−1) for the binary-expansion sequence

**Problem record** (lefttosolve /api/problems/mo-456138):
- Author: MathOverflow user231922.
- The statement includes UPD1 ("if binary 1xyz is a term then so are 110xyz and 1XYZ where the last one is the same as 1xyz with rewrite 1 → 10") and UPD2 (programs).
- There are no forum posts.

**OEIS findings:**
- I computed a(0..39) = 0,1,2,6,4,12,20,26,8,24,40,52,72,100,164,106,… and b = 0,1,2,4,6,8,12,16,20,24,26,32,40,48,52,64,72,80,96,100,104,106,128,…
- **Neither sequence is in the OEIS:**
  - Searching any 9 or more consecutive terms of a, or 12 or more of b, gives 0 results.
  - The 11-term prefix of b matches only A219653, which diverges at the 12th term (30 against our 32).
  - b/2 is not in the OEIS either.
- The block counts of b in [2^k, 2^(k+1)) are 1,1,2,2,4,4,7,…, which is A002865 (partitions with no part 1). That matches the conjecture.
- The nearest known encoding is **A114994** (Adams-Watters 2006): numbers whose binary expansions encode partitions, with exactly A000041(n) terms in [2^(n−1), 2^n) (Shevelev's formula). It is a different set from b: b contains 6 = 110, which A114994 excludes. So it is related but is not a proof of this statement.
- An OEIS full-text search for "456138" gave 0 results. A search for "partitions binary encoding 2^(n-1)" gave A227451, A114994, A225620 and others, none of which is this sequence.

**arXiv searches** (9 queries, about 50 hits examined):
- `all:partitions+AND+all:%22binary+expansion%22+AND+all:bijection` (0 hits).
- `all:%22partition+numbers%22+AND+all:%22binary+weight%22` (0 hits).
- `all:partitions+AND+all:%22binary+encoding%22+AND+all:sequence` (0 hits).
- `all:%22integer+partitions%22+AND+all:%22binary+words%22+AND+all:encoding+AND+all:%22powers+of+2%22` (0 hits).
- `all:%22partitions%22+AND+all:%22recursively+defined+sequence%22+AND+all:binary` (0 hits).
- `all:mathoverflow+AND+all:partitions+AND+all:binary` (0 hits).
- `all:partitions+AND+all:binary+AND+all:encoding` (114 hits; I read the top 25):
  - 2408.16910 (Irving, generalized Burge correspondence between partitions and binary words) is the only conceptually related hit. It is a different encoding and not this sequence.
  - 2611.25331 (semi-Fibonacci partition tree). Not relevant.
- `all:%22partitions%22+AND+all:%22binary+representation%22+AND+all:%22partition+function%22` (0 hits).
- `ti:partitions+AND+ti:binary` (33 hits): binary partitions (powers of 2), BSP trees and similar. Not relevant.

**Zenodo:** "456138" gave 0 results. `mathoverflow partition binary` gave no relevant hits; the top results included a 2025 "mathoverflow-answers" dataset, which I did not open.

**Verdict: NO PRIOR PROOF FOUND outside MathOverflow; novelty is UNVERIFIED.**
- The decisive source, the MO thread's answers and comments, could not be read. UPD1 shows the asker already had a self-similar description, and an answer there may well have given the bijection with partitions.
- A reviewer must read https://mathoverflow.net/questions/456138 before confirming.

---

## Summary (30-second read)

- **One clear prior proof:** oeis-a369802 (Eytzinger inversions, 2a(n) + n = A261692(n)) was proved for all n on 2026-09-27 by Tomer Haver (Zenodo 10.5281/zenodo.22996908, "A proof of the identity in OEIS A369802", Theorem 2). He used the same insertion argument as our Lean proof, so it should be treated as **known**, with only the formalization new.
- **Five with no prior proof** on OEIS, arXiv (4 to 13 API queries each, closest PDFs grepped) or Zenodo (all 1312 OEIS-tagged records): a328196, a341261, a145053, a291834 and a351899.
- **Caveats:**
  - **a341261** is Walnut-decidable and sits right next to recent Walnut work (Shallit 2502.03312; Bosma et al. 2503.04122; Ashburn 2610.04842, Oct 2026). None of these papers mentions A341260/1/2, but non-arXiv Walnut material was not searched.
  - **a145053:** Ma & Zhang are depositing Hardin-array proofs on Zenodo daily, though none covers 3×3 block sums yet.
  - **a291834:** conjecture 1 is a classical prime-swap argument.
  - **a351899:** the contents of thatnealpatel/proofs, which made Beisel's other conjecture "known", were not searched.
- **One unverifiable:** for mo-456138 nothing was found off MathOverflow, and neither sequence is in the OEIS. The MO thread itself (unreachable, and access was refused) remains the decisive unchecked source.
- **Not searched for any id:** MathOverflow, paywalled journals, Google Scholar, GitHub Lean libraries and the full text of Zenodo PDFs.

---

## Second batch

**Date:** 2026-11-30. **Scope:** read-only. I posted nothing, committed nothing and deleted nothing. **Ids:** oeis-a341262, oeis-a124254, oeis-a363321, oeis-a228781, oeis-a308605, oeis-a220672, oeis-a092035, and our own oeis-a225147 and oeis-a386656.

**Method:** the same as the first batch.
- **OEIS JSON** for each entry, its cross-references and the entries that cite it.
- **arXiv export API** (titles, abstracts, authors and comments), with the full PDFs of the closest hits grepped or read.
- **Zenodo:** per-id queries, plus a fresh harvest of all 1312 records matching "OEIS". I grepped their titles, descriptions and keywords for every A-number in this batch and its siblings (A341260/1, A228780, A030057/8, A220671, A217475, A100074, A156201, A156377, A188458, A386655/7) and for key words (orchard, Mustonen, Melham, Farey, practical numbers, Gladkovskii, Lambert).

**New sources this time:**
- Several hosts outside the brief turned out to be reachable: Crossref, Semantic Scholar, cs.umd.edu, mathworld.wolfram.com, raw.githubusercontent.com and trureturing.org.
- github.com pages and api.github.com returned 403 for the-omega-institute/trureturing and lefttosolve2/open-math-agents ("GitHub access to this repository is not enabled for this session"). I did not call add_repo.

**Correction to REVIEW_PRESCREEN.md:** the Kruskal DOI given there (10.1016/j.jcss.2007.10.002) is wrong; it resolves to Guerraoui–Kuznetsov's consensus paper. The correct DOI is **10.1016/j.jcss.2007.06.004** (JCSS 74(4), 2008, 587–597).

### B1. oeis-a124254: forest-and-trees visibility, radius 1/n ⇒ visible trees are the primitive (x, y) with x² + y² < n²

**OEIS findings:**
- **A124254:** revision 30, 2023-04-07. Cicuttin's conjecture (Feb 2023) is unproved in the entry.
- **A124255** ("square of distance to most distant visible tree", same model, last edited 2019-01-16) contains this comment by **Charlie Neder, Jan 15 2019**:

  > "It is known that, for any coprime x and y, the closest point to the line from (0,0) to (x,y) is 1/sqrt(x^2 + y^2) units away from it (see e.g. the first linked paper in A047896). Since tree trunks intersect lines that are closer than 1/n units, we must have that a(n) < n^2. In addition, a(n) cannot be divisible by the square of any prime p not congruent to 1 modulo 4 [...] we have that a(n) is the largest number < n^2 that is either a product of primes congruent to 1 modulo 4 or twice such a product."

  This is an informal sketch of exactly our characterization, posted four years before the A124254 conjecture:
  - The hiding direction is "lines closer than 1/n units".
  - The claim that the largest primitive norm below n² is attained silently uses the visibility direction.
  - It is not rigorous: tangency, and obscuring the whole trunk rather than the centre ray, are not addressed. But a reviewer may cite it.
- **A124256** and **A344533** have nothing relevant.

**Kruskal 2008 (read in full):** author's PDF, https://www.cs.umd.edu/~kruskal/papers/orchard.pdf, dated January 14, 2008.
- **What it does not contain:** it never asks which individual trees are visible. Its questions are (i) the minimal radius that blocks every line of sight out of a circular orchard and (ii) the radius that blocks the view between some pair of trees.
- **What it does contain, which hurts us:**
  - **Lemma 4.2:** "Let W be an irreducible point outside of an orchard that is closest to the orchard. Then the orchard has a line-of-sight if and only if the radius of the trees is less than 1/|W|." The proof uses Stern–Brocot neighbours P, Q and the distance 1/|P+Q| from P to the ray (C, P+Q).
  - **Corollary 4.3:** with S_{i−1} ≤ R < S_i (the primitive norms), there is a line of sight iff r < 1/S_i.
  - **Theorem 4.4:** for integer R, there is a line of sight iff r < 1/√(R²+1).
  - Take R = √(n²−1). The orchard is then exactly the primitive points with |P| < n, and S_i ≥ n. Corollary 4.3 then says that trunks of radius 1/n (tangency blocks, as in our closed-disc model) block every ray beyond the disc. That is essentially our "hidden" direction, up to a short extra step: a far trunk must be blocked before the segment reaches it.
  - Our "visible" direction is the elementary fact that every lattice point off the line OP is at distance ≥ 1/|P| from it. That is Fact 3.2 / Lemma 4.2 again, and the fact Neder quotes.
- **Allen 1986** (Amer. Math. Monthly 93(2), 98–104, DOI 10.1080/00029890.1986.11971759): paywalled, **not read**. Kruskal says Allen "solves it using trigonometric techniques" and generalizes it to non-integer radius; that is the see-out problem, not per-tree visibility. I cannot confirm whether Allen states per-tree visibility.
- **Chamizo, arXiv:math/0607699** (hyperbolic orchard problem), §5: "One can also consider, so to speak, negative orchard problem, asking for the maximal ε such that it is possible to see all the visible points in the circle of radius R. In Euclidean setting the solution is the same as that of the original problem". This asserts the "every primitive point in the disc is visible" direction in the Euclidean case, without proof or citation.
- **Not readable:**
  - Hening & Kelly, "On Pólya's orchard problem", Rose-Hulman Undergrad. Math. J. 7(2) (2006): the PDF endpoint returned an HTML challenge page.
  - MathWorld's page gives only the see-out bounds.

**Zenodo, one hit (closest in kind, but NOT a proof of our statement):**
- **Mark Kim, "Coprime Lattice Points in a Disc: A Möbius Formula and an O(sqrt M) Algorithm for the Sequences A304651, A175341 and A124254"**, Zenodo 23764050, 2026-10-29.
- The abstract says it proves "A124254(n) = P(n^2 − 1)/8 ... proving the combinatorial conjecture regarding the forest-and-trees problem in A124254".
- The PDF's Corollary 1(c) proves only the counting identity: the number of coprime pairs x ≤ y with x² + y² < n² equals P(n²−1)/8.
- Remark 1 says explicitly: **"We do not discuss the geometric definition of that entry."** So it does not prove the visibility claim. A reviewer skimming the abstract may think it does; Remark 1 is the rebuttal.

**arXiv** (16 queries):
- `all:orchard+AND+all:visibility` (19 hits): Sarkar 2605.00918 (Big-Line-Big-Clique; not relevant), Chamizo math/0607699 (see above), Adiceam–Tsokanos 2111.01843 (spiral sets). The rest are agriculture or phylogenetics.
- `all:%22orchard+problem%22` (11 hits): Sylvester–Gallai/orchard-planting papers, plus Chamizo.
- `au:kruskal+AND+all:orchard`, `all:polya+AND+all:orchard`, `all:P%C3%B3lya+AND+all:orchard`, `all:%22orchard+visibility%22`, `all:orchard+AND+all:%22lattice+points%22`, `all:%22forest+problem%22+AND+all:lattice+AND+all:visible`, `all:%22forest+problem%22+AND+all:polya`, `all:%22visible+lattice+points%22+AND+all:disks`, `all:%22visible+points%22+AND+all:%22lattice%22+AND+all:radius+AND+all:trees`, `all:%22visible+trees%22+AND+all:lattice`, `all:%22orchard%22+AND+all:%22Stern-Brocot%22` and `all:A124254`: 0 hits each.
- `all:visibility+AND+all:%22tree+trunks%22` (1 hit) and `all:%22forest-and-trees%22` (174 hits, top 20 read): irrelevant.
- **Papers citing Kruskal (via Semantic Scholar), grepped for Allen/Kruskal/orchard:**
  - Adiceam 1509.04188 ("Allen extended this result to the case when the disk has a non-integer radius and Kruskal dealt with ... any lattice").
  - Boshernitzan 1805.11679 ("this problem was solved by Allen").
  - 2603.16332.
  - None describes per-tree visibility.

**Zenodo queries:** "124254" (4 records, irrelevant), `"orchard problem"` (3 records: orchard-planting t3(15) and a hexagonal visibility-degree paper, not relevant), `orchard visibility lattice`, `OEIS forest trees visible` and `Polya orchard` (noise). In the OEIS harvest, only Kim 23764050 matched.

**Verdict: POSSIBLE PRIOR ART.** No written rigorous proof of the full visibility statement was found. However:
- (1) Neder's 2019 comment in A124255 sketches exactly this characterization.
- (2) Kruskal's Corollary 4.3 (2008) gives the hiding direction almost immediately.
- (3) Chamizo (2006) asserts the visibility direction as known.

A reviewer could reasonably call the result "known/folklore (A124255, Kruskal 2008)". Our best case is "first rigorous proof of a folklore fact". Not searched: Allen 1986, Hening–Kelly 2006 and Honsberger's *Mathematical Gems* (none readable), MathOverflow and Google Scholar.

### B2. oeis-a092035: (π/e)² = 12 Σ (−1)^(k+1)/k² cos(√(2k²π²/3 − 4))

**OEIS findings:**
- Revision 22, 2026-11-16. Bala's conjecture is dated Jun 20 2022.
- The cross-reference A100074 credits Gosper–Ismail–Zhang (1993) for the x = 3 case.

**Prior proof found (by direct substitution):**
- **Qian, "A Characterization of Umbral Calculus Inspired by Fractional Sums", arXiv:2103.09117** (submitted 2021-03-16, 15 months before Bala's conjecture). Corollary 3.3 ("Gosper series"), eq. (3.8), p. 20.
- **Hypotheses:** J(z) = Σ a_{2n} z^{2n}/(2n)! with |a_n| ≤ C(1+n)^{ν_a} and |J(z)| ≤ C e^{|Im z|}(1+|z|)^{ν_J}, where ν_a, ν_J < 1, and b ∈ ℂ.
- **Conclusion:** Σ (−1)^n/n² · J(√(b² + π²n²)) = −π²J(b)/12 − π²J′(b)/(4b). It is printed as Σ from n = 0; the n = 0 term must be read as excluded.
- **Substitution:**
  - Take J(z) = cos(cz) with c = √(2/3), so the growth hypotheses hold because c < 1, and take b = i√6.
  - The argument becomes √(2π²n²/3 − 4).
  - J(b) = cosh 2 and J′(b)/b = −(1/3) sinh 2.
  - So Σ_{n≥1} (−1)^n cos(√(2π²n²/3 − 4))/n² = −π²(cosh 2 − sinh 2)/12 = −π²e^{−2}/12, which is exactly Bala's identity.
- The same substitution with c² = x/3 gives Bala's whole family π²/(12eˣ). The condition c ≤ 1 explains his range 0 ≤ x ≤ 3.
- Our own `notes/open-problem-publication-review.md` already records this; I re-derived it from the PDF.
- **Caveats:** Qian's paper is an unrefereed arXiv preprint, and it says it generalizes Gosper–Ismail–Zhang [5] "to every complex number" b. Gosper–Ismail–Zhang (Illinois J. Math. 37 (1993)) itself was **not read**: Project Euclid returned an HTML page.

**arXiv:** `all:A092035`, `all:%22strange+summation+formulas%22`, `au:gosper+AND+au:ismail`, `all:%22sampling+theorem%22+AND+all:%22cos%22+AND+all:series+AND+all:%22pi%5E2%22` and `all:bala+AND+all:%22pi%2Fe%22`: 0 hits each. Qian was found through our earlier notes, then verified.

**Zenodo:** "092035" (irrelevant), `"strange summation"` (0), `Bala conjecture pi e cosine series` (Ma & Zhang Bala papers on other entries; none on A092035 or A100074). Nothing matched in the OEIS harvest.

**Verdict: PRIOR PROOF FOUND** (Qian 2021, arXiv:2103.09117, Cor. 3.3 eq. (3.8), by direct substitution). Expect "known".

### B3. oeis-a225147 (own fleet): Gladkovskii's 2013 continued fraction −T(0)/(1+2x)

**OEIS findings:**
- **The entry itself already contains, unmarked as a conjecture:**
  - Gladkovskii's Sep 29 2014 J-fraction "G.f.: −1/T(0), T(k) = 1 + 2x + (k+1)²(3x)²/T(k+1)";
  - the e.g.f. −exp(−2x) sech(3x);
  - Luschny's a(n) = −(−3)^n skp(n, 2/3) (Swiss-Knife polynomials, A153641);
  - Bala's a(n) = −6^n E(n, 1/6).
- **The conjectured 2013 form is an algebraic rewrite of the 2014 J-fraction.**
  - Put u = 1+2x and c_k = 9(k+1)²x². The 2013 recursion T(k) = 1 − c_k/(c_k + u²/T(k+1)) simplifies to T(k) = u²/(c_k·T(k+1) + u²).
  - Substituting T(k) = u/R(k) gives R(k) = u + c_k/R(k+1), which is the 2014 J-fraction, and −T(0)/u = −1/R(0).
  - So the only non-trivial content is the 2014 J-fraction, which the OEIS lists as a plain formula.
- **The 2014 J-fraction follows from material already in the OEIS:**
  - **A153641** (Bala, Mar 11 2012): "O.g.f. as a J-fraction: z/(1−x·z+z²/(1−x·z+4z²/(1−x·z+9z²/...)))" for the Swiss-Knife polynomials.
  - Setting x = 2/3 and z = −3t and applying Luschny's formula gives exactly −1/(1+2t+9·1²t²/(1+2t+9·2²t²/...)).
  - Alternatively, use the classical Stieltjes (1889) / Rogers (1907) J-fraction for sech, which **A122045** cites with a Stieltjes link, together with the standard shift-by-binomial-transform and scaling rules.
  - The e.g.f. follows from Bala's Euler-polynomial formula, since 2e^t/(e^{6t}+1) = e^{−2t} sech(3t).
- **Siblings:** the same Gladkovskii Nov 12 2013 "conjecture T(0)/(1+cx)" pattern appears in A156201, A156377, A156746, A188458 and A212435. The site has already confirmed a156201, a156377 and a156746 as routine (pre-screen).

**arXiv:**
- `all:A225147` (0).
- `all:gladkovskii` (2 hits): 2411.07513 (ζ(3) continued fraction) and 1208.2243 (sec + tan continued fraction). Neither covers this family.
- `all:%22continued+fraction%22+AND+all:%22euler+polynomials%22+AND+all:%22generating+function%22` (0).
- `all:%22J-fraction%22+AND+all:%22Euler+polynomials%22` (1 hit): Dilcher–Jiu 2006.15236, J-fractions for E_{2k+ν}(x). Related, but not this g.f.
- `all:%22euler+polynomials%22+AND+all:%22continued+fraction%22` (2 hits): also Ofir David 2308.02567 (polynomial continued fractions; not this).
- `all:sokal+AND+all:zeng+AND+all:%22continued+fractions%22` (4 hits): Sokal–Zeng 2003.08192 and Deb–Sokal. These are general master J/S-fractions; I did not check whether they specialize to this one.
- `all:%22secant+numbers%22+AND+all:%22continued+fraction%22+AND+all:%22binomial+transform%22` (0).

**Zenodo:** "225147" (114 records, all chemistry or irrelevant), `Gladkovskii continued fraction` and `Euler polynomials continued fraction OEIS` (no relevant record). Nothing in the OEIS harvest for A225147/A156201/A156377/A188458 or Gladkovskii.

**Verdict: PRIOR ART: effectively KNOWN.**
- The conjectured fraction is a two-line equivalence transform of the entry's own unconditional 2014 J-fraction.
- That J-fraction follows from Bala's 2012 J-fraction (A153641) with Luschny's formula, or from Stieltjes–Rogers for sech.
- No written proof of the 2013 form itself was found. Expect "known/routine", and also "twin" of a156201, from which our proof was adapted.

### B4. oeis-a386656 (own fleet): Hanna's Lambert-W e.g.f., a(n) mod 6 = 4, 3, 2, 1, 0, 1 for n ≥ 6

**OEIS findings:**
- Revision 11, 2025-08-24. Still "Conjecture"; no proof or link.
- The siblings A386655 and A386657 are in the same state.

**trureturing (read via raw.githubusercontent.com): PRIOR PROOF FOUND.**
- `D5/S3/Combinatorics/HannaLambertW/OeisA386656LambertWEgfModSix.lean` at commit 607344834be7f70e4c459ca1cc19f46072332be1 (57 lines) proves `theorem result : claim`, where:
  - `claim` is `∀ n : ℕ, 6 ≤ n → ∃ z : ℤ, (z : ℚ) = a n ∧ z % 6 = ([4, 3, 2, 1, 0, 1] : List ℤ).getD ((n - 6) % 6) 0`, which is the same as ours because (n−6) % 6 = n % 6;
  - `a m := egf 3 m`.
- The parent file `OeisA386655LambertWEgfModSix.lean` (513 lines, no `sorry` found by grep) defines:
  - `W := mk fun m => if m = 0 then 0 else (-(m:ℚ))^(m-1)/m!`, the same series as ours;
  - `egf q m := m! * Σ_{n ∈ range (m+1)} coeff m ((C (q^n) * X + W)^n) / n!`, the same finite-sum formalization as ours.
- The parent file proves `egf_closed`, the integer closed form, via Lagrange inversion and T = W. It also proves a general mod-6 reduction `closedZ_reduce` for every base q, with result theorems for q = 2, 3, 4, 5.
- trureturing.org/research/oeis-a386655-hanna-lambert-w-egf-mod-six/ reports: "Repository record: proved". It says the four result declarations "settle the four explicitly published congruence conjectures". It describes the route as "The classical Abel–Lagrange exponential-of-W identity and the finite-ring binomial calculation", the same mathematics as our proof (Abel's identity, closed form, then mod 2 and mod 3).
- **Limits of this check:**
  - The file header itself says "Escape audit unfinished: issues/19849". I checked only these two files, not their imported dependencies (NonnestingOneThreeTwoTwo.lagrange_coefficient and QuarticEGFModFour.F).
  - The **date** (committed Oct 22 2026, merged in trureturing PR #20334 at 17:28:53 UTC) comes from our own `notes/oeis-a386656.md`. I could **not** re-verify it: GitHub commit, PR and API pages returned 403.
  - I also could **not open upstream PR #58605** (403). Its content, that @MasonEAX1337 links this theorem and proposes delisting A386655/6/7, comes from our own notes only.
- **Also earlier on the site itself** (per our notes, not re-checked): @Genbox's integer-closed-form proof #42821 (Nov 28) and @caa1982's #62646 (Nov 29), both before our #73964.

**arXiv:** `all:A386656`, `all:hanna+AND+all:%22lambert+w%22+AND+all:congruence`, `all:%22lambert+w%22+AND+all:%22generating+function%22+AND+all:%22mod+6%22`, `all:%22abel+identity%22+AND+all:%22lambert%22+AND+all:OEIS` and `all:%22Lambert+W%22+AND+all:OEIS+AND+all:conjecture`: 0 hits each.

**Zenodo:** "386656" (0 results), `Hanna LambertW` and `Lambert W generating function congruence mod 6` (noise). The OEIS harvest has "Lambert" matches (24399358, 24366920, 23861147, 23051121), but their titles concern other generating functions, and none mentions A38665x.

**Verdict: PRIOR PROOF FOUND.** trureturing's Lean theorem `OeisA386656LambertWEgfModSix.result` has the same definitions, the same claim and the same classical route, dated (per our notes) Oct 22 2026, five weeks before ours. Expect "known". The only possible distinction is independent authorship.

### B5. oeis-a341262: complement of the Wythoff ceiling array has gaps {2, 3, 5, 10, 13}

**OEIS findings:** revision 8; the only later edit is the 2021-12-24 "cf." fix. No links. The only entries that cite it are A341260 and A341261.

**arXiv** (new queries; the first batch's Wythoff/Walnut searches for a341261 also cover this, see §2):
- `all:A341262`, `all:%22wythoff%22+AND+all:%22complement%22+AND+all:array`, `all:%22Fibonacci+word%22+AND+all:%22difference+sequence%22+AND+all:kimberling` and `all:walnut+AND+all:%22Wythoff%22+AND+all:%22difference%22`: 0 hits each.
- In the first batch I grepped Ashburn 2610.04842 (with its Walnut ancillary file), Shallit 2502.03312, Bosma et al. 2503.04122 and Shallit 2006.04177 for A341260/1/2, with no match.

**Zenodo:** "341262" (1 irrelevant record) and `"Wythoff ceiling"` (0). Nothing in the OEIS harvest.

**Verdict: NO PRIOR PROOF FOUND.** Caveats as for a341261: the statement is Walnut-decidable, and non-arXiv Walnut material was not searched. It is also a near-twin of our own a341261.

### B6. oeis-a363321: Farey coincidences, a(n)/|F_n| → 0

**OEIS findings:**
- Revision 23, 2025-02-16. The conjecture is unproved; the links are MathWorld and Wikipedia only.
- The siblings A363300, A262669 and A262670 (same author family) have no relevant proof.

**arXiv:**
- `all:A363321`, `all:%22farey+sequence%22+AND+all:%22equally+spaced%22`, `all:%22farey+fractions%22+AND+all:%22uniform+distribution%22+AND+all:coincid`, `all:%22farey+sequence%22+AND+all:%22i%2F%28N-1%29%22`, `all:farey+AND+all:%22fixed+points%22+AND+all:index` and `all:%22farey+sequence%22+AND+all:%22rank%22+AND+all:%22position%22`: 0 hits each.
- Control queries: `all:farey+AND+all:sequence` (139 hits; top 20 read) and `all:%22farey+sequence%22+AND+all:%22equidistributed%22` (11 hits). These are equidistribution and fine-scale statistics papers (Marklof; Kesseböhmer–Stratmann; Saha 1811.02768, whose abstract is unrelated). None counts coincidences of F_n(i) with i/(|F_n|−1).

**Zenodo:** "363321" (irrelevant) and `"Farey sequence" equally spaced` (no relevant record). Nothing in the OEIS harvest.

**Verdict: NO PRIOR PROOF FOUND.** The risk is "trivial": a(n) ≤ n·τ(|F_n|−1) against |F_n| ~ 3n²/π².

### B7. oeis-a228781: Mustonen's minimal polynomial of S2(p) for odd primes p

**OEIS findings:**
- Revision 36, 2025-11-05. The formula is still "Conjecture from Seppo Mustonen".
- **Mustonen's paper** (OEIS local copy /A108716/a108716.pdf, read) presents the formula as an experimental conjecture:
  - "my conjecture is that L(n) is the square root of the greatest root of equation (6) ... So far I have tested this conjecture for all n ≤ 301 numerically".
  - Equation (5), "at least for primes n", is ours up to scaling by n².
  - He proves the separate chord-squares polynomial facts, not this one.
- **Lang, arXiv:1210.1018** (grepped): no mention of Mustonen's formula or of S2(p).

**arXiv:** `all:mustonen` (64 hits, all physics or other Mustonens), `all:A228781`, `all:%22regular+polygon%22+AND+all:diagonals+AND+all:%22minimal+polynomial%22`, `all:%22sum+of+all+diagonals%22+AND+all:%22regular%22`, `all:%22chords%22+AND+all:%22regular+polygon%22+AND+all:%22total+length%22` and `all:%22regular+polygon%22+AND+all:%22diagonal+lengths%22` (0 hits each).

**Zenodo:** "228781" (irrelevant) and `Mustonen polygon diagonals`. The second returned Grubb–Wolird, Integers 21 (2021) #A40 (Zenodo 10816775), which I read: it is about ratios of diagonals and metallic means, not this. Nothing in the OEIS harvest.

**Verdict: NO PRIOR PROOF FOUND.** The risk is "classical": telescoping to cot(π/2p), the tan² root polynomial, and Eisenstein at p.

### B8. oeis-a308605: every value of A030057 is a value of A308605

**OEIS findings:**
- Revision 40, 2024-11-29. The conjecture is unproved.
- **A030057** has Marcus's comment (2013): "a(n) > n if and only if n belongs to A005153 [practical], and then a(n) = sigma(n) + 1".
- **A119347** links Stewart, "Sums of distinct divisors", Amer. J. Math. 76 (1954), which is paywalled and **was not read**.
- The only entries citing A308605 are A083207 and A119347.
- The result is a short elementary consequence:
  - Let m be the largest practical "prefix" of n. Then every divisor of n not dividing m exceeds σ(m)+1, so A030057(n) = σ(m)+1 = A308605(m).
  - I did not find this lemma stated anywhere, but Stewart 1954 may contain it.

**arXiv:**
- `all:A308605` (0).
- `all:%22practical+numbers%22+AND+all:%22subset+sums%22` (1 hit): Pomerance–Weingartner 2007.11062, not this.
- `all:%22distinct+subset+sums%22+AND+all:divisors` and `all:%22practical+numbers%22+AND+all:stewart+AND+all:sigma` (0 hits each).

**Zenodo:** "308605" (irrelevant) and `"practical numbers" divisors subset sums` (Somu–Li 8349076; Hughes, "Sums of Distinct Divisors of Factorials", 24473994; titles only, neither about this). Nothing in the OEIS harvest.

**Verdict: NO PRIOR PROOF FOUND**, with a "classical (Stewart 1954)/trivial" risk.

### B9. oeis-a220672: Lang's Chebyshev generalization of Melham's conjecture, fifth powers (m = 2)

**OEIS findings:**
- Revision 13, 2020-01-22.
- A220671 says that x = i gives "the original Melham conjecture for Fibonacci numbers". Lang's h(2,n,x²) structure is still conjectural there.

**Related literature (partial prior art):**
- **Sun, Xie & Yang, arXiv:1502.03294 (2015)**, read: proves Melham's Conjecture 1.1 for Fibonacci numbers, all m. The sum L1L3···L_{2m+1}·Σ F_{2k}^{2m+1} equals (F_{2n+1}−1)²·P_{2m−1}(F_{2n+1}) with integer P. This is the x = i case of a whole family, including our m = 2 numeric specialization (cf. our sibling oeis-a217475).
- It quotes **Wang & Zhang, Bull. Math. Soc. Sci. Math. Roum. 55 (2012) 95–103, Cor. 2**: the Fibonacci-polynomial version L1(x)···L_{2m+1}(x)·Σ F_{2j}(x)^{2m+1} = (F_{2n+1}(x) − x)·H_{2m}(x; F_{2n+1}(x)) with integer H. That is a polynomial analogue, but with only a single factor rather than Lang's squared denominator P(n,x²)², and without the fixed cubic part −3z + 8z² + 4z³ or the degree claim. Wang–Zhang was **not read**: journal, not on arXiv.
- Others cited (Ozeki; Prodinger, Fibonacci Quart.; Chu–Li) were not read.

**arXiv:**
- `all:A220672` (0).
- `all:melham+AND+all:conjecture` (1 hit) and `all:melham+AND+all:fibonacci+AND+all:%22odd+powers%22` (1 hit): both Sun–Xie–Yang.
- `all:%22Chebyshev+polynomials%22+AND+all:melham` (1 hit): Belbachir 2610.24667, about arctan identities, not this.
- `all:melham` (22 hits): also Martinjak–Vrsaljko 1508.04953 (Melham sums for Pell sequences) and Adegoke 1706.00407 (fourth powers). Neither covers this.
- `all:%22alternating+sums%22+AND+all:%22fifth+powers%22`, `all:%22alternating+sums%22+AND+all:%22fifth+powers%22+AND+all:fibonacci` and `all:%22Lang%22+AND+all:%22Chebyshev%22+AND+all:%22Melham%22` (0 hits each).
- `all:%22odd+power+sums%22+AND+all:%22Lucas%22` (1 hit): Sun–Xie–Yang again.

**Zenodo:** "220672" (irrelevant) and `Melham conjecture Chebyshev` (Melham's own reciprocal-sum papers; not this). Nothing in the OEIS harvest.

**Verdict: POSSIBLE PRIOR ART (partial).** Sun–Xie–Yang 2015 gives the Fibonacci-number (x = i) case for all m, and Wang–Zhang 2012 a single-factor polynomial version. No proof was found of Lang's full polynomial statement (squared factor, exact cubic part, deg h = 3n, h(−1) = −14). The risk is "routine extension of the Wang–Zhang / Sun–Xie–Yang method".

### Not searched (all nine ids)

- MathOverflow.
- Paywalled journals: Allen 1986, Stewart 1954, Wang–Zhang 2012, Gosper–Ismail–Zhang 1993, Fibonacci Quarterly.
- Google Scholar.
- The contents of other Lean collections (thatnealpatel/proofs, formal-conjectures), and trureturing beyond the two A38665x files.
- The full text of Zenodo PDFs, apart from Kim 23764050 and Grubb–Wolird 10816775.
- The two GitHub PRs (#58605 and trureturing #20334), which were unreachable (403).

### Summary (second batch)

Of the nine ids, three are effectively known and two more carry real prior-art risk:
- **oeis-a386656 (ours):** PRIOR PROOF FOUND. The-omega-institute/trureturing holds a sorry-free Lean theorem `OeisA386656LambertWEgfModSix.result` with identical definitions and claim and the same Abel–Lagrange route, dated Oct 22 2026 according to our notes (date not re-verified; GitHub pages returned 403).
- **oeis-a092035:** PRIOR PROOF FOUND by direct substitution. Qian 2021 (arXiv:2103.09117, Cor. 3.3 eq. (3.8)) with J(z) = cos(√(2/3)·z) and b = i√6 gives (π/e)² exactly, 15 months before Bala's conjecture.
- **oeis-a225147 (ours):** effectively KNOWN. The conjectured 2013 fraction is an equivalence transform of Gladkovskii's own unconditional 2014 J-fraction in the same entry. That J-fraction follows from Bala's 2012 Swiss-Knife J-fraction (A153641) with Luschny's formula, or from Stieltjes–Rogers for sech.
- **oeis-a124254:** POSSIBLE PRIOR ART. Charlie Neder's 2019 comment in A124255 sketches the same characterization. Kruskal 2008 (read in full; correct DOI 10.1016/j.jcss.2007.06.004) does not state per-tree visibility, but his Corollary 4.3 gives the hiding direction almost immediately. Chamizo 2006 asserts the visibility direction as known. Kim's Zenodo 23764050 claims to prove "the combinatorial conjecture" but, by its own Remark 1, proves only the counting identity. Allen 1986 was not readable.
- **oeis-a220672:** POSSIBLE PRIOR ART (partial). Sun–Xie–Yang 2015 settles the Fibonacci (x = i) case, and Wang–Zhang 2012 gives a weaker polynomial version.
- **No prior proof found** (each with a routine/trivial/classical risk): oeis-a341262 (also a twin of our a341261), oeis-a363321, oeis-a228781 (Mustonen's paper itself calls it a numerically tested conjecture) and oeis-a308605 (Stewart 1954 unread).

The realistic confirmable core of this batch is a341262, a363321, a228781 and a308605, all at risk of being discounted as routine. a124254 is the best of the rest but should be expected to be contested.
