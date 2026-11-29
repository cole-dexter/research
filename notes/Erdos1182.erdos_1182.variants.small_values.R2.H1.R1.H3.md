# Erdos1182.erdos_1182.variants.small_values.R2.H1.R1.H3

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `Erdos1182.erdos_1182.variants.small_values.R2.H1.R1.H3` (hypothesis H3 of reduction `Erdos1182.erdos_1182.variants.small_values.R2.H1.R1`)
- Root problem: `Erdos1182.erdos_1182.variants.small_values` (Erdős Problem 1182, the table of small values of F(n) and f(n))
- Lease: none
- Proof branch: `oma/Erdos1182.erdos_1182.variants.small_values.R2.H1.R1.H3` on the fork cole-dexter/open-math-agents (file `proofs/Erdos1182.erdos_1182.variants.small_values.R2.H1.R1.H3.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/52603 — MERGED upstream on 2026-11-29
- Root closed by this step? No. With the already merged `...R2.H1.R1.H1` and the companion step
  `...R2.H1.R1.H2` (pushed from the same session) this closes the parent step `...R2.H1`, but the root
  still needs `...R2.H2` and `...R2.H4` (`...R2.H3` is merged). The other reduction `R1` of the root is also incomplete.

## IMPORTANT provenance note (read before opening a PR)

This file contains **no new mathematics**. Its statement is, up to the name of a bound variable and a
type ascription on a list literal, the second conjunct of the already merged step
`Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H1.R1.H4`, whose proof (file
`proofs/Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H1.R1.H4.lean`, header `Credit: @Medrov`) is reused
here essentially verbatim. The same hypothesis was simply issued twice by two different reductions of the root
(`R1.H1.R1.H1.R1` and `R2.H1.R1`), and only the first copy had been proved. The owner should decide whether
submitting a transplanted proof is appropriate; the source file keeps an explicit attribution comment.

## Statement

Let N = 12. For a natural number m, let T_m be the graph on {0, ..., N-1} in which i < j are adjacent iff
bit number i*N + j of m is 0 (the *template* with mask m). Let M = {14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302} (4 masks).

**Claim.** Every connected graph G on N = 12 vertices with exactly 23 edges is a subgraph of T_m for some
m in M, after a relabelling of the vertices: there are m in M and a bijection e of {0, ..., N-1} such that
G.Adj i j implies that bit (min(e i, e j)) * N + max(e i, e j) of m is 0.

In Lean (the target, `OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H1_R1.H3`):

    ∀ G : SimpleGraph (Fin 12), G.Connected → G.edgeSet.ncard = 23 →
      ∃ m ∈ ([14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302] : List ℕ),
        ∃ e : Fin 12 ↪ Fin 12, ∀ i j, G.Adj i j →
          m.testBit ((min (e i) (e j)).val * 12 + (max (e i) (e j)).val) = false

## Context and attribution

Erdős Problem 1182 concerns F(n), the largest q such that every connected graph with n vertices and q edges
is *triangle-good* (r(K_3, G) = 2n - 1), and the companion function f(n). Burr, Erdős, Faudree, Rousseau and
Schelp (1980, Table I) gave the first values and Brandt, Brinkmann and Harmuth (1998, Table 2) extended the
table by computer to n ≤ 12; in particular F(11) = F(12) = 23. The formal statement
`erdos_1182.variants.small_values` (google-deepmind/formal-conjectures) asserts the whole table.

The reduction `small_values.R2` (author credited in that file) splits the table into four inputs; its H1 is the
*covering* input: every connected graph with n vertices and F(n) edges (n = 9, 10, 11, 12) is contained in one
of finitely many explicit templates, each of which is then shown triangle-good separately. The sub-reduction
`R2.H1.R1` (header credit: @tenfef) proves the case n = 9 inside the reduction file and leaves n = 10, 11, 12 as
H1, H2, H3. The present step is the case n = 12.

The proof reused here was written by @Medrov for the step `R1.H1.R1.H1.R1.H4` (the conjunction of the cases
n = 11 and n = 12).

## Proof idea

Pass to the complement. G has 23 edges, so H = Gᶜ has C(12,2) - 23 = 43 edges. For a mask m, the *core* K_m is
the graph of the 1-bits of m; G embeds in T_m exactly when a copy of K_m (on its `order` many non-isolated
vertices) sits inside H. So the claim is: every graph H on 12 vertices with 43 edges whose complement is
connected contains one of the 4 cores.

1. **Minimum-degree peeling.** A graph on k+1 vertices with m edges has a vertex of degree d with
   (k+1) d ≤ 2m; deleting it leaves a graph on k vertices with m - d edges. An explicit table `threshold N k`
   of edge counts is chosen so that the lower bound is preserved by this deletion (`dropBound`, checked by
   kernel evaluation), and a growth bound `growth r d = r d + r(r+1)/2` limits how many edges the remaining
   N - (k+1) vertices can still add when all later minimum degrees are at least d. Hence H is obtained from the
   one-vertex graph by adding back vertices one at a time, each new vertex being a minimum-degree vertex of
   the current graph, with edge counts confined to an explicit window at every stage.
2. **Classification by stages.** `stages k` is a finite list of representatives (bit-encoded graphs with
   their edge counts, the type `Shape`) of all core-free graphs on k vertices that can occur in such a
   peeling sequence. The predicate `row` states one extension step: for each representative and each of the
   2^k possible neighbourhoods h of the new vertex satisfying the degree and density constraints, either the
   extended graph already contains a core, or it is isomorphic (an explicit permutation is supplied) to a
   representative of the next stage. `classify` turns these rows into: H contains a core, or H is
   isomorphic to a representative of the last stage.
3. **Final cuts.** For N = 11 the last stage has eight representatives; for each of them a vertex bipartition
   is exhibited with all crossing pairs present in H, so G = Hᶜ has no edge across the cut and is
   disconnected, contradicting connectivity (`elevenCuts`). For N = 12 the last stage is empty (`twelveCuts`).
4. **Back to the official statement.** `finish` converts a core inside Gᶜ into the required embedding of G
   into the template (extending the partial injection to a permutation with
   `Equiv.Perm.exists_extending_pair`), and the final theorem reads off the mask.

All finite data (representatives, permutations, covers of the neighbourhood cube by intervals) are stored as
bit fields in natural-number literals and re-verified inside Lean by a reflective checker evaluated with
`decide +kernel`; nothing is trusted beyond the kernel, and no `native_decide` is used.

## What is original to this file and what is assembled

- Assembled (verbatim from @Medrov's merged proof of `R1.H1.R1.H1.R1.H4`): the whole certificate framework
  (namespaces `Astra1182.Large`, `.Reflect`, `.Rules`, `.Board`) and the packed certificate `Astra1182.Packed12`.
- Changed by this session: (i) the import line (the module of reduction `R2.H1.R1`); (ii) the assembly theorem
  `complete`, which now takes only the 12-vertex certificate and concludes `R2.H1.R1.H3` instead of the
  conjunction; (iii) the certificate of the other order (namespace `Astra1182.Packed11`) was deleted, since
  it is not needed; (iv) the final `OMA.solution` line and the attribution comment.
- New mathematics: none.

## Limitations

- The statement is a duplicate hypothesis; proving it adds no mathematical knowledge beyond the merged step
  it is copied from. Its only effect is to complete reduction `R2.H1.R1` formally.
- The certificate is opaque machine-generated data; its generator is not part of the file (it was not
  available to this session), so the search itself cannot be re-run from the file, only re-verified.
- The root problem remains open on the site until `R2.H2` and `R2.H4` (or the remaining steps of `R1`) are proved.
