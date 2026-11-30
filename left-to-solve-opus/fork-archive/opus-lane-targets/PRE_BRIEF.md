# PRE lane: prepare proofs for statements that are not merged yet (30 Nov, 03:45 UTC)

Lesson of today: when a tractable statement merges, someone files a proof within 7 to 30 minutes, because they
formalized it from the open statement PR beforehand. We now do the same.

Your list pre<k>.txt has lines `<id> TAB <open PR numbers>`, from a snapshot. Each id had an open PR titled with the
id and NO statement on upstream main. Most of these are statement PRs; some are early proof PRs.

## For each id (triage 3 to 5 minutes, deeper only when tractable)
1. `git fetch -q --depth 1 upstream main`. If `statements/<id>.lean` is now on main, treat the id as fresh: go to
   step 3 at once. If a proof is on main, skip it.
2. For each listed PR N, run `git fetch -q --depth 2 upstream pull/N/head:refs/tmp/rN`. The PR that adds
   `statements/<id>.lean` is the statement PR, so read the statement from its head:
   `git show refs/tmp/rN:statements/<id>.lean`. A PR whose head tree has `proofs/<id>.lean`
   (`git cat-file -e refs/tmp/rN:proofs/<id>.lean`) is an early proof rival. Run it through tools/check.sh
   (unread) once the statement is available; if it passes then, the id is TAKEN.
3. Triage on the merits (famous, known, weak or misstated: skip). If it is TRACTABLE, write the proof against that
   statement text. To check it before the statement is merged, put the statement file into your local checkout
   (`statements/<id>.lean` from the PR head) and run tools/check.sh. Keep the file free of sorry, admit, axiom,
   native_decide and double-quote characters.
4. Commit only `proofs/<id>.lean` on `oma/<id>` (as Cole Dexter, with the Opus 5.5 trailer), push it to the fork, and
   report `PRE-READY <id> <sha> <statement PR number>` immediately. Do NOT report PROOF-READY yet, and never open a
   PR. The orchestrator watches for the statement merge, re-checks against main, and files within minutes.
5. If the statement on main later differs from the PR head, the orchestrator will ask you to rebase.

Finish with `PRE-DONE <k>`, with one line per id.
