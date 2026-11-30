import sys,pickle,re
sys.path.insert(0,'/tmp/w/r')
from notes import edges
def slug(s): return re.sub(r'[^A-Za-z0-9._-]','-',s)[:80]
def red_notes(pid,rn,n,mask,gname,segs,nR,nS,nb,author):
    rid='%s.R%d'%(pid,rn); nh=len(segs)-1
    Hhex={'A':'0xcb94e332f53ae143a3b6933356490b','B':'0xacb96354eb266b51b2b6553699403b'}[gname]
    E=edges(mask,n)
    hl='\n'.join('- H%d: for every assignment a, if a satisfies every clause of `baseF`%s, then a satisfies every clause of `seg%d` (%d explicit clauses).'%(j,(' and every clause of `seg%d`'%(j-1) if j>1 else ''),j,len(segs[j-1]['Lout'])) for j in range(1,nh+1))
    return f'''# {rid} (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `{rid}` of the step `{pid}` (file `reductions/{rid}.lean`, {nb} bytes), {nh} hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/{slug(rid)}`; the proofs of its hypotheses are on `oma/{slug(rid)}.H1` ... `.H{nh}`
- Status: Verified locally with the checker of tools/oma.sh check (tools/check.sh, verdict ACCEPTED); upstream PR not yet opened.
  ORDER MATTERS: this reduction must be merged before the proofs of `{rid}.H1..H{nh}` can be submitted
  (a step needs its reduction merged first).
- Root problem fully closed: no. With this reduction and its {nh} step proofs the leaf `{pid}` is closed.

## Why a reduction

The step `{pid}` says that the graph G on [{n}] with edges {{{', '.join('%d%d'%e for e in E)}}} (mask {mask}) cannot be glued to
the 16-vertex graph H (mask {Hhex}) into a (4,5)-Ramsey graph (statement and context: see the notes of the
sibling leaves, e.g. `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.md`; the theorem is
McKay-Radziszowski 1995; the reduction isolating this leaf was written by {('@'+author) if author else 'the author of its reduction file'}).
All siblings were proved by replaying a resolution refutation in the Lean kernel. For this instance the shortest
refutation we could find ({sum(len(s['toks']) for s in segs)} tokens) does not fit into one proof file (512 KiB limit, about 155 000
tokens). The refutation is therefore cut into {nh+1} consecutive segments, one per file.

## Statement of the hypotheses

Let `baseF` be the CNF of the instance: the {nR} Ramsey clauses of (G, H) in the {16*n} variables x_(i,j) followed by
the {nS} lex-leader symmetry clauses (same construction as in the sibling leaves; both are computed by functions
defined in the file, nothing is hidden in data). Let `seg1`, ..., `seg{nh}` be explicit lists of clauses (pairs of bit
masks: positive literals, negative literals) written in the file.
{hl}
A clause (p, n) is satisfied by a when p and n are disjoint and some variable v has bit v set in p with a v = true or
bit v set in n with a v = false; this is spelled out in the hypotheses with Nat.testBit only, so the steps do not
depend on any private definition of the file.

Mathematically: `seg_k` is the set of derived clauses of the refutation that are still needed after its k-th cut
(the "live" learned clauses), so H_k is a self-contained propositional implication between explicit CNFs.

## What `main` proves

`main : H1 -> ... -> H{nh} -> (the step)`. Given a hypothetical gluing x without K_4 / independent 5-set, the file
(1) replaces x by a lexicographically maximal element of its Aut(G) x Aut(H)-orbit (lemma `exists_lexmax_orbit`),
(2) builds the assignment a (matrix entries, extended to the auxiliary symmetry variables) and proves that a
satisfies every clause of `baseF` (`ramseyClauses_sound`, `symClausesAux_sound`),
(3) obtains from H1, ..., H{nh} that a satisfies `seg{nh}`, and
(4) replays the last segment of the refutation ({segs[-1]['steps']} resolution chains, {len(segs[-1]['toks'])} tokens) from `baseF` and `seg{nh}` down to the empty
clause by kernel computation (`decide +kernel`), a contradiction.
So the reduction does real work: the symmetry reduction, the semantic bridge from graphs to CNF, and the final
part of the refutation are all proved here; what is left to the steps is purely propositional.

## Originality / assembly

The checker framework (clauses as bit masks, `resStep`, `runSteps`, lex-leader soundness, `ramseyClauses`) is the
one of the merged sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`
(all definitions made `private`, as the reduction format requires). New here: the idea of cutting one resolution
refutation into kernel-checkable segments with explicit interface clause lists, the lists themselves, the final
segment, and the proof of `main`. The refutation was found with CaDiCaL 2.1.2 and post-processed (re-derivation,
trimming, absorption of single-use lemmas) by our own untrusted scripts.

## Limitations

The hypotheses are certificates' interfaces, not human-meaningful lemmas: they are specific to this instance and
have no interest beyond closing it. A cube split (e.g. on x_(1,0)) would be more readable; the segment split was
chosen because it gives exact control of the file sizes.
'''
def step_notes(pid,rn,k,n,mask,seg,nb,nh):
    rid='%s.R%d'%(pid,rn); sid='%s.H%d'%(rid,k)
    return f'''# {sid}

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `{sid}` (hypothesis H{k} of our reduction `{rid}`, which is NOT yet merged upstream)
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Proof branch: `oma/{slug(sid)}` (file `proofs/{sid}.lean`, {nb} bytes)
- Status: Verified locally with the checker of tools/oma.sh check (tools/check.sh, verdict ACCEPTED) against the local
  copy of the reduction; upstream PR not yet opened. It can only be submitted after `reductions/{rid}.lean`
  (branch `oma/{slug(rid)}`) is merged.
- Root problem fully closed: no. Once `{rid}` and its {nh} steps are merged, the leaf `{pid}` is closed.

## Statement

Propositional. With `baseF` the CNF of the gluing instance (G mask {mask} on {n} vertices against the 16-vertex
graph H; Ramsey clauses and lex-leader symmetry clauses) and `seg{k-1 if k>1 else k}`{', `seg%d`'%k if k>1 else ''} the explicit clause lists of the
reduction file: every assignment a : N -> Bool satisfying all clauses of `baseF`{' and of `seg%d`'%(k-1) if k>1 else ''} satisfies all {len(seg['Lout'])}
clauses of `seg{k}`. See `notes/{rid}.md` for the context (McKay-Radziszowski's R(4,5) <= 25, the gluing leaf,
and why the refutation is cut into segments).

## Proof

Segment {k} of the resolution refutation: {seg['steps']} derived clauses, each a linear chain of binary resolutions
(longest chain {seg['maxchain']}, {len(seg['toks'])} tokens). The file loads the clauses of `baseF` selected by a bit mask{' together with `seg%d`'%(k-1) if k>1 else ''}
into a binary-tree clause store, replays the chains (`runSeg`, proved sound: every stored clause stays true
under any assignment satisfying the inputs; each resolution step is validated by `resStep_sound`), and finally
compares the contents of {len(seg['outSlots'])} designated slots with `seg{k}` (`eqCl`, proved to imply equality). The computation
is discharged by `decide +kernel`. The lists `baseF` and `seg*` are not restated: they are inferred by
unification from the hypothesis, so the proof is checked against exactly the lists of the reduction.

## Originality / assembly

Clause representation, `resStep`, `BTree`, `runChain` and their soundness lemmas are reused from the merged
sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`. New: `runSeg`, `eqCl`,
`checkSeg`, `seg_sound` (replay of a segment that does not end in the empty clause) and the certificate.

## Limitations

A certificate check for one instance; no mathematical content beyond the reduction it belongs to.
'''
