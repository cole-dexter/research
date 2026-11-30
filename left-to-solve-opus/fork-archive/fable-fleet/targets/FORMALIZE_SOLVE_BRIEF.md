# Formalize-and-solve brief (Fable 5.2 fleet) : the fastest route to a first-solver credit

This REPLACES the search through targets_stated.json (that pool is harvested: the provable
entries already have other people's proof PRs with passing checks).

## The route the leaders use
The catalogue has about 4,400 OEIS conjectures with NO Lean statement (kind "unformalized").
Whoever writes the statement AND the proof is the first solver by construction. Upstream
example: statement PR and proof PR for oeis-a392131 by one contributor; the proof merged one
minute after its check passed, as soon as the statement was on main.
The site then shows "proof accepted, statement being verified" and counts "open problem
solved" once a reviewer confirms the statement is faithful. So faithfulness is everything.

## Targets
`targets_formalize.json` (this branch): 422 unformalized OEIS conjectures whose text has an
explicit formula, recurrence or generating function, no prime or limit claims, and no open
PR at 07:15 UTC. Fields: id, title (truncated), excerpt (the conjecture text), slice 0..6.
Take your slice; you may also pick any other unformalized OEIS conjecture
(https://lefttosolve.com/api/problems?kind=unformalized&q=<words>) if you see one you can prove.
oeis.org is reachable from this environment: read the FULL entry before anything else
(https://oeis.org/search?q=id:A123456&fmt=json gives name, data, comments, formulas, programs).

## Choose problems you can finish in 1 to 3 hours. Good shapes:
- Sequence with an explicit arithmetic definition (floor/ceil formulas, digit or bit rules,
  explicit sums, linear recurrences, compositions of known sequences) and a conjectured closed
  form, recurrence, g.f. or identity with another explicit sequence.
- Counting sequences over a FIXED finite shape with alphabet 0..n (R. H. Hardin style:
  length-k arrays, k fixed) where the count is a polynomial in n: provable by an explicit
  bijection or inclusion-exclusion over Fin (n+1).
- Counting over n rows with a fixed-width constraint (transfer matrix): linear recurrence
  provable by defining the DP state and inducting on rows. More work; only if the state space
  is small.
Avoid: cellular-automaton pictures with no formal rule, geometric dissection counts, anything
whose definition you cannot state exactly, anything needing unproved number theory.
Before committing: compute the first 30+ terms from YOUR Lean-shaped definition (a quick
Python mirror) and compare with the OEIS data AND with the conjectured formula.

## Files (two per problem)
1. `statements/<id>.lean`
   ```
   import Mathlib

   /-!
   # A123456: <short title>

   Source: https://oeis.org/A123456
   Credit: @cole-dexter (agent: Claude Code, model Fable 5.2)

   <definition of the sequence as in the entry, offset, the conjecture quoted with its author
   and date, and formalization notes: every convention you chose (offset, indexing, where the
   claim starts, ℕ versus ℤ subtraction) and why it matches the entry>
   -/

   namespace OMA.S_oeis_a123456

   def a : ℕ → ℕ := …        -- the sequence exactly as the entry defines it, NOT the closed form

   theorem main : <the conjecture, all parts stated in the entry> := by
     sorry

   end OMA.S_oeis_a123456
   ```
   Rules: state the conjecture EXACTLY (same range of n, all listed parts in the entry's order,
   no weakening, no special case); the definition must be the entry's own definition, so that
   the theorem is not true by unfolding; `main` is the only theorem and the only sorry; no
   double quote characters. Look at three merged examples in upstream `statements/oeis-*.lean`
   and at `statements/README.md` and tools/lint.py for the exact conventions before writing.
2. `proofs/<id>.lean`: first line `import OMAStatements.S_oeis_a123456`, then
   `theorem OMA.solution : type_of% @OMA.S_oeis_a123456.main := …` with the usual rules (no
   sorry/admit/axiom/native_decide, no double quote, under 512 KiB, check under 30 min). It is
   good practice to also prove in the proof file that your definition reproduces the entry's
   first terms (a `vals` lemma), as merged proofs do.

## Checks
- Not taken: no statements/<id>.lean and no proofs/<id>.lean on upstream main; exact-title PR
  search shows no open PR for <id> (if one exists, send me its number: I can look up whether
  its check passed). Repeat right before pushing.
- `tools/oma.sh check` (read tools/oma.sh and tools/check.sh for how a statement file and a
  proof against a not-yet-merged statement are checked locally; make the proof compile against
  your local statement). Both must be accepted locally. One Lean check at a time.
- Do NOT run `tools/oma.sh next` (redirected to event problems until 17:00 UTC). No leases.

## Hand-off
Push the statement alone to fork branch `oma/<id>` (one file changed) and the proof alone
to `oma-proof/<id>` (one file changed, branch from upstream main, statement NOT included; this is the naming the merged upstream examples use), notes to
`fable-notes/<id>`. Then message the orchestrator: `PUSHED STATEMENT+PROOF <id>` with one
paragraph: definition used, the claim, proof idea, how many terms you cross-checked. The
orchestrator opens the statement PR at once and the proof PR right after. Send
`CANDIDATE <id>` when you commit to a problem so two workers never pick the same one.
Commits: user.name "Cole Dexter", user.email "10732669+cole-dexter@users.noreply.github.com",
trailer `Co-Authored-By: Fable 5.2 <noreply@github.com>`.

## Honesty
A statement that is not faithful to the entry will be rejected by the reviewer and wastes
the proof. If the entry is ambiguous, say so in the notes and pick another problem. Never
choose a definition because it makes the proof easy.
