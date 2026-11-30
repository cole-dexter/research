import sys,re
def edges(mask,n):
    return [(i,j) for j in range(n) for i in range(j) if (mask>>(j*(j-1)//2+i))&1]
def notes(pid,hk,n,mask,gname,c,a,nR,nS,nAutL,nAutG,fbytes,form):
    red=pid.rsplit('.H',1)[0]
    slug=re.sub(r'[^A-Za-z0-9._-]','-',pid)[:80]
    Hhex={'A':'0xcb94e332f53ae143a3b6933356490b','B':'0xacb96354eb266b51b2b6553699403b'}[gname]
    E=edges(mask,n)
    varform = 'w : Fin (2^%d), with x_{i,j} = bit (16 i + j) of w'%(16*n) if form=='w' else 'rows : Fin %d -> Fin 16 -> Bool, with x_{i,j} = rows i j'%n
    return f'''# {pid}

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `{pid}` (hypothesis H{hk} of the merged reduction `{red}`)
- Root problem: `RamseyNumbers.ramsey_number_four_five` (the Ramsey number R(4,5) = 25)
- Lease: none
- Proof branch: `oma/{slug}` (file `proofs/{pid}.lean`, {fbytes} bytes)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR not yet opened
- Root problem fully closed by this step: no. The reduction tree of R(4,5) still has many open leaves
  (other gluing instances and the structural steps R1.H2.*, R1.H3, R2.*); this file closes one leaf only.

## Statement

Let G be the graph on vertex set [{n}] = {{0,...,{n-1}}} with edge set
E(G) = {{{', '.join('%d%d'%e for e in E)}}} (edge mask {mask}: the pair i < j is an edge iff bit j(j-1)/2 + i of the
mask is set), and let H be the graph on [16] with edge mask {Hhex} in the same encoding.
A 0/1 matrix x in {{0,1}}^({n} x 16) (in the Lean statement: {varform}) defines a graph
G +_x H on the disjoint union [{n}] + [16] by adding the cross edge (i, j) iff x_{{i,j}} = 1.

**Theorem (H{hk}).** For every x there are a colour c in {{true, false}}, S a subset of [{n}] and T a subset of [16] with
|S| + |T| = 4 if c = true and = 5 if c = false, such that S is a clique of G (c = true) or an independent set of G
(c = false), T is likewise a clique / independent set of H, and x_{{i,j}} = c for all i in S, j in T.
Equivalently: no gluing G +_x H is a (4,5)-Ramsey graph, i.e. every gluing contains a K_4 or an independent set of size 5.

## Context and attribution

R(4,5) = 25 is due to B. D. McKay and S. P. Radziszowski (J. Combin. Theory Ser. B 64 (1995) 309-322). Their proof of
R(4,5) <= 25 fixes a vertex of a hypothetical (4,5)-graph on 25 vertices and shows that no pair of smaller Ramsey
graphs (neighbourhood / non-neighbourhood parts) can be glued along a bipartite graph; the bulk of the proof is a
computer enumeration of such gluings. A complete formal proof (HOL4) was given by T. Gauthier and C. E. Brown (2024).
In this project the root statement comes from google-deepmind/formal-conjectures; the reduction that isolates this
particular gluing instance (one {n}-vertex graph G against one 16-vertex graph H) was written by the author of
`reductions/{red}.lean` (see that file and its pull request for attribution). This note concerns only the leaf H{hk}.

## Proof

The statement is a finite propositional claim in the {16*n} Boolean variables x_{{i,j}}. Its negation is the CNF
Phi with one clause for every pair (S, T) as above:
 - c = true : for S a clique of G with |S| = a in {{1,2,3}} and T a clique of H with |T| = 4 - a: OR_(i in S, j in T) not x_{{i,j}};
 - c = false: for S independent in G with |S| = a in {{1,2,3,4}} and T independent in H with |T| = 5 - a: OR_(i in S, j in T) x_{{i,j}}.
(S or T empty never occurs: the checker enumerates the listed sizes only, which is sound; these are {nR} clauses.)
The theorem is equivalent to the unsatisfiability of Phi, which is certified in three layers.

1. **Symmetry reduction (lex-leader).** Aut(G) x Aut(H) acts on matrices x by permuting rows and columns and preserves
   the property. Here |Aut(G)| = {nAutL} and |Aut(H)| = {nAutG}; both lists are written in the file and checked by
   kernel computation (`checkAuto`). Among the finitely many images of a counterexample x one with lexicographically
   maximal reading (column-major order of the cells) is again a counterexample and satisfies, for every listed pair
   (alpha, gamma), x >=_lex x o (alpha, gamma). For each of the {nAutL*nAutG-1} non-identity pairs the first {a[3]} positions of
   this lexicographic constraint are encoded by the usual chain of clauses with fresh prefix-equality variables
   ({nS} clauses in total); soundness of this encoding (existence of an extension of the assignment to the fresh
   variables) is proved once and for all in the file (`symClausesAux_sound`).
2. **Resolution refutation.** The file contains an explicit resolution refutation of Phi together with the symmetry
   clauses: {c['steps']} derived clauses, each obtained by a linear chain of binary resolutions on previously available
   clauses (input chain lengths at most {c['maxchain']}, {len(c['toks'])} tokens in total, at most {c['nslots']} clauses alive at any time).
   Only the input clauses actually used are loaded (bit masks `rMask`, `sMask`).
3. **Kernel replay.** Clauses are pairs of natural numbers (bit masks of positive / negative literals); a verified
   function `resStep` performs one resolution step and is proved sound (`resStep_sound`: if both premises are true
   under an assignment, so is the resolvent, and a step is rejected unless exactly one variable clashes). `runSteps`
   replays the token stream on a binary-tree clause store and returns true only when the empty clause is derived;
   `runSteps_sound` turns `runSteps ... = true` into False under any assignment satisfying all loaded clauses.
   The computation is discharged by `decide +kernel`, i.e. by the Lean kernel itself (no native_decide, no axioms
   beyond propext, Classical.choice, Quot.sound).

The final theorem unfolds H{hk}, feeds the matrix x to `refute_of_checkInstance`, and matches the statement of the
reduction literally.

## What is original here, what is assembled

- The Lean checker framework (namespace `OMA.R45`: clause representation, `resStep`, `runSteps`, the lex-leader
  soundness proof, `ramseyClauses`, `refute_of_checkInstance`) is reused verbatim from the merged sibling proof
  `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean` in this repository (its authors deserve
  the credit for the framework){'; the only change is the constant `g16Mask`, replaced by the mask of the present H' if gname=='B' else ''}.
- New in this file: the instance data. The automorphism lists of G and H, the symmetry specification, and the
  resolution certificate were computed for this step: the CNF was solved with CaDiCaL 2.1.2 (learned-clause
  minimisation and shrinking switched off, which gives short antecedent chains), the LRAT proof was re-derived clause by
  clause with a minimum-cost unit-propagation search (to shorten chains), trimmed backwards from the empty clause, and
  packed into {max(1,c['nslots'].bit_length())}-bit tokens with slot reuse so that the file stays below the 512 KiB limit.
- The mathematics (the gluing method and the truth of the statement) is McKay-Radziszowski's; nothing new is claimed.

## Limitations

- This is a certificate check, not a human-readable argument: it shows that this one pair (G, H) cannot be glued, and
  says nothing about other pairs. The certificate is specific to the edge masks above.
- Trust rests on the Lean kernel evaluating `checkInstance` (a few minutes of kernel computation) and on the soundness
  lemmas in the file; the external SAT solver and the Python/C++ post-processing are untrusted.
- The root problem R(4,5) = 25 remains open in this project until all sibling leaves and the structural steps are proved.
'''
