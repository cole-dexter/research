# FX lane: first proof of an unassigned formal-conjectures target (30 Nov, 01:00 UTC)

Owner: Cole Dexter (cole-dexter). Your list fx<k>.txt has about 40 formal-conjectures targets (Erdos, OEIS, Wikipedia,
Green, papers) with no proof on upstream main and no direct open rival PR in the 23:54 UTC snapshot, ordered so that
variants and special cases come first. None was in an earlier FC list. Follow FC_BRIEF.md on this branch for the procedure
(statement and skeleton from https://lefttosolve.com/api/problems/<id>, proof file rules, tools/check.sh accepted with
peak heap <= 4.5 GB and <= 600 s, push oma/<id> only, never open PRs), with these changes:
- Triage ALL ids quickly (1-3 minutes each), then work the most feasible ones for up to about 3 hours in total.
- Rival rule: an open PR by someone else whose title is the id means TAKEN, unless it is REJECTED
  (https://lefttosolve.com/api/pending?handle=<author>&view=open-rejections). A rejected rival is still TAKEN if its head
  passes the checker on current main (many were rejected only for statement timing): git fetch --depth 2 upstream
  pull/<N>/head:refs/tmp/r<N>; copy its proofs/<id>.lean into place WITHOUT reading it; tools/check.sh. If accepted, skip.
- Never prove a weakened version, never exploit a formalization slip (report MISSTATED), and skip results already proved
  in the literature (check erdosproblems.com and the formal-conjectures file comments).
- Report PROOF-READY / DISPROOF-READY / CANDIDATE / MISSTATED to session_01DpPJSkQUFByURmtgKz1Bpk, then FX-DONE <k>.
No budget restriction.
