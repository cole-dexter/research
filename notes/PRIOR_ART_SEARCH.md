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
