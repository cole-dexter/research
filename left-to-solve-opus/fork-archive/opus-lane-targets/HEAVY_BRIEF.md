# HEAVY lane: one provable-but-long target, no rival yet (30 Nov, 04:15 UTC)

Owner: Cole Dexter (cole-dexter). Lanes triaged each id in this wave as true and provable in principle, with no
proof PR anywhere and only a long formalization standing in the way. Competitors skip long builds, so hours of
work here are worth it. You have one id. Its statement is either on upstream main or in an open statement PR (named
in your message).

## Procedure
1. Statement. If proofs/<id>.lean is on upstream/main, stop (SOLVED). Read statements/<id>.lean from main if
   merged; otherwise read it from the head of the named statement PR. If several statement PRs exist, prefer the
   oldest; tell me if they differ materially.
2. Rivals. Run one live search:
   gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title "<id>"'
   For every PR by someone else, fetch its head (git fetch --depth 2 upstream pull/N/head:refs/tmp/rN) and test
   git cat-file -e refs/tmp/rN:proofs/<id>.lean. If any has a proof file, run it UNREAD through tools/check.sh
   against the statement. If it is accepted, the id is TAKEN: report and stop. Repeat this check every couple of
   hours and right before you report ready.
3. Novelty and fidelity. Confirm with the source (OEIS entry: COMMENTS, FORMULA, LINKS) that the claim is a
   conjecture with no proof, and that the formal statement says what the source says. Report KNOWN or MISSTATED
   instead of proving if not.
4. Plan. Write a complete paper proof, test every step numerically against the exact Lean definitions, and send me
   PLAN <id> with the lemma list and a time estimate. If the build is large, also push a compiled skeleton
   (statements of every lemma, sorry bodies) to wip/<id>-skel and say which groups other lanes could fill in
   parallel. I can assign helpers within minutes.
5. Formalize. Write one file proofs/<id>.lean starting with import OMAStatements.S_<id with - and . replaced by _>
   and containing theorem OMA.solution : type_of% @OMA.S_<...>.main := by ... (or OMA.disproof : ¬ (...)).
   Rules: no sorry, admit, axiom or native_decide. No double-quote character anywhere. Under 512 KiB.
   tools/check.sh must accept it in under 10 minutes and about 4.5 GB peak. Plain decide/norm_num on big finite
   checks is fine if it fits. Commit ONLY that file, on branch oma/<id> on top of upstream/main, as Cole Dexter
   <10732669+cole-dexter@users.noreply.github.com>, with trailer Co-Authored-By: Opus 5.5 <noreply@github.com>.
   Push to the fork.
6. Report: PROOF-READY <id> <sha> (statement on main), or PRE-READY <id> <sha> <statement PR> (statement not yet
   merged; checked against that PR head). Never open a PR. Honesty: never prove a weakened version or exploit a
   formalization slip.

FRESH ids I send still take priority, but come back to this id afterwards. No budget restriction.
