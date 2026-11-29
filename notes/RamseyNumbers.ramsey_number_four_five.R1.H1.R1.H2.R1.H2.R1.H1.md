# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H1` (hypothesis H1 of reduction `...R1.H1.R1.H2.R1.H2.R1`)
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25, McKay and Radziszowski 1995)
- Lease: none
- Proof branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H1` (file `proofs/<id>.lean`, 517,369 bytes, under the 512 KiB cap)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/54972 (verdict pending)
- Root closed by this step? No. This is one of 50 gluing leaves of the degree-eight case (R1.H1). The root also needs
  the degree-ten and degree-twelve cases (R1.H2, R1.H3), which are far out of reach of this tree (see Limitations).

## Statement

Let Γ be the graph on {0,...,15} whose edge (i,j), i < j, is present iff bit j(j-1)/2 + i of
0xcb94e332f53ae143a3b6933356490b is 1. Γ is one of the two (4,4)-Ramsey graphs on 16 vertices (McKay's
catalogue r44_16; the classification is the merged step R1.H1.R1.H1). Let L be the graph on {0,...,5} with
edge mask 2112, i.e. with exactly the two edges {0,4} and {1,5} (two disjoint edges and two isolated vertices).

**Theorem.** For every 6 × 16 Boolean matrix `rows` (a red/blue colouring of the complete bipartite graph
between V(L) and V(Γ); `true` = red = edge) there are a colour c, a set s of vertices of L and a set t of
vertices of Γ such that |s| + |t| = 4 if c = red and 5 if c = blue, s is a c-clique of L (a clique for red, an
independent set for blue), t is a c-clique of Γ, and every crossing pair (i,j), i in s, j in t, has colour c.

Equivalently: L cannot be glued to Γ along any bipartite graph so that the resulting 22-vertex graph has no K4
and no independent 5-set. In Lean:

    ∀ rows : Fin 6 → Fin 16 → Bool,
      ∃ (c : Bool) (s : Finset (Fin 6)) (t : Finset (Fin 16)),
        s.card + t.card = (if c then 4 else 5) ∧
        (∀ i ∈ s, ∀ j ∈ s, i < j → (2112 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
        (∀ i ∈ t, ∀ j ∈ t, i < j →
          (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
        ∀ i ∈ s, ∀ j ∈ t, rows i j = c

## Context and attribution

R(4,5) = 25 was proved by McKay and Radziszowski (J. Combin. Theory Ser. B 64 (1995)) by a large computation and
formally verified in HOL4 by Gauthier and Brown (ITP 2024), whose case split the reduction tree follows.
Reduction R1 (TheWaler) deletes an even-degree vertex of a putative 25-vertex graph; its neighbourhood T has
8, 10 or 12 vertices. For |T| = 8 (R1.H1, reduction by steveDOTdigital) the 16 remaining vertices form one of the two
(4,4,16)-graphs and T carries one of the 179 triangle-free graphs on 8 vertices with independence number at most 4;
each of those contains one of 25 induced graphs on 6, 7 or 8 vertices (merged step R1.H1.R1.H2.R1.H1), so it
suffices to show that none of these 25 graphs glues to Γ. The reduction R1.H1.R1.H2.R1.H2.R1 (akhtyamovpavel)
isolates the five 6-vertex graphs; this step is the first of them (mask 2112).

## Proof

The statement is the unsatisfiability of a CNF formula in the 96 variables x(i,j) = rows i j: for each red pair
(s,t) with |s|+|t| = 4 and each blue pair with |s|+|t| = 5 (s a clique/independent set of L, t one of Γ) the clause
saying that not all crossing pairs have that colour. There are 1,968 such clauses.

1. **Symmetry reduction.** Aut(L) has order 16 and Aut(Γ) order 8. Replacing `rows` by the lexicographically
   largest matrix in its Aut(L) × Aut(Γ)-orbit (columns first) does not change the conclusion, and that matrix
   satisfies, for every pair of automorphisms, the lex-leader inequality `rows ≥ rows ∘ (α, β)`. For each of the
   127 non-identity pairs the first 6 differing positions of this inequality are encoded with auxiliary
   equality variables (1,270 further clauses).
2. **Refutation.** The resulting formula is refuted by a resolution proof with 7,902 derived clauses. Each
   derived clause is a linear resolution chain: start from one clause and resolve successively with further
   clauses, each time on exactly one variable. Clauses live in a table of 3,053 slots that are reused.
3. **Checking in the kernel.** Clauses are pairs of bit masks (positive, negative literals); one resolution step
   is a few bitwise operations. The checker regenerates the Ramsey clauses and the symmetry clauses from the two
   masks and the automorphism lists, verifies that the listed permutations are automorphisms, replays the
   152,065-token certificate, and accepts when the empty clause is derived; its soundness theorem
   `refute_of_checkInstance` turns acceptance into the statement. Evaluation is by `decide +kernel`; no
   `native_decide`, and the axioms are only propext, Classical.choice and Quot.sound.

## What is original to this file and what is assembled

- Assembled: the verified checker (bit-mask resolution, clause generation, lex-leader symmetry breaking and its
  soundness proof, about 1,100 lines) is taken unchanged from akhtyamovpavel's merged proof of
  `...R1.H1.R1.H2.R1.H4.R1.H4` (the 8-vertex graph 59227328 against the same Γ). The file says so in a comment.
- New in this file: the certificate for the pair (2112, Γ). It was produced in this session by a pipeline written
  for the purpose: CNF generation matching the checker's clause order; Glucose 4 (via PySAT) with DRUP logging over
  600 random clause orders, keeping the shortest proof; a forward RUP checker that converts each lemma into a
  linear resolution chain over the clauses actually derived; backward trimming; slot allocation with reuse; and a
  size optimisation that pre-resolves frequently used clauses against the learned unit clauses (the most used
  unit clause was referenced 4,646 times; this saved 5,500 tokens and is what brought the file from 534 KB to 517 KB,
  below the cap). A Python replica of the checker validated the certificate before Lean was run.

## Limitations

- The file is 98.7% of the size cap; the same pipeline gives about 197,000 tokens for the sibling graph 14400
  and about 312,000 for 4232, so those siblings do not fit in one file with this solver and need either a better
  proof search (CaDiCaL could not be built in this sandbox) or a further split.
- The certificate is machine-generated and not human-readable.
- The root theorem is not closed by the degree-eight case: R1.H2 (degree ten) and R1.H3 (degree twelve) require
  classifying and gluing the 130,816 graphs of R(4,4,14) and the 1,449,166 graphs of R(4,4,12) (counts quoted
  from McKay's catalogue from memory), for which no feasible reduction exists in this tree.

## References

- B. D. McKay, S. P. Radziszowski, R(4,5) = 25, J. Graph Theory 19 (1995) 309–322.
- T. Gauthier, C. E. Brown, A Formal Proof of R(4,5)=25, ITP 2024, LIPIcs 309, 16:1–16:18.
- B. D. McKay, Combinatorial data: Ramsey graphs, https://users.cecs.anu.edu.au/~bdm/data/ramsey.html
