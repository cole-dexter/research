# RV lane: problems blocked only by a rival PR that may be broken (30 Nov, 02:40 UTC)

Owner: Cole Dexter (cole-dexter). Each line of your list rv<k>.txt has a problem id, a tab, then the numbers of open
PRs by other people whose title was that id in a snapshot about 16 hours old. Every id has a merged statement and
NO proof on upstream main as of 02:15 UTC. Earlier waves skipped these as TAKEN. But the merger gives verdicts oldest
first from a queue of about 14,000, and a rival whose file fails the checker is rejected and leaves the problem open.
Someone thought each of these problems was tractable enough to attempt.

## Procedure for each id, in list order

1. `git fetch -q --depth 1 upstream main`. If `git cat-file -e upstream/main:proofs/<id>.lean` succeeds, the problem
   is solved: mark it SOLVED and move on.
2. Refresh the rivals with ONE live search:
   `gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title "<id>"' --jq '.items[]|"\(.number) \(.user.login) \(.title)"'`.
   Keep the PRs by anyone other than cole-dexter whose title is the id, `proof: <id>` or `disproof: <id>`. Reduction
   and step titles (`<id>.R1`, `<id>.R1.H2`) do not count. Pace searches at about one every 3 seconds.
3. For each kept PR N, oldest first:
   - Run `git fetch -q --depth 2 upstream pull/N/head:refs/tmp/rN` and `git diff --stat refs/tmp/rN~1 refs/tmp/rN`.
     If it does not add `proofs/<id>.lean` (it is a statement PR, for example), it is not a proof rival.
   - Otherwise write its file out WITHOUT READING IT: `git show refs/tmp/rN:proofs/<id>.lean > /tmp/rival_N.lean`.
     Run it through `tools/check.sh` against current main, the same way you check your own files: copy it to
     `proofs/<id>.lean` in a detached checkout of upstream/main, then remove it afterwards.
   - Record only the verdict line: accepted, or rejected with the first line of the reason.
   - If ANY rival is accepted, the id is TAKEN: stop and move on.
   - Never open, quote, summarise or adapt a rival's proof. The check is only to learn whether it is valid.
4. If no proof rival is accepted (all rejected, or none left open), the id is effectively FREE. Then:
   - Triage it on its merits: read the statement, its source and its header, and check that it is not famous or
     already settled in the literature.
   - If it is tractable, prove or disprove it yourself from scratch (1 to 3 hours for good ones). Never prove a
     weakened version or exploit a formalization slip; report those as MISSTATED.
   - Proof file rules: start with `import OMAStatements.S_<id with - and . replaced by _>`. Write
     `theorem OMA.solution : type_of% @OMA.S_<...>.main := by ...` or
     `theorem OMA.disproof : ¬ (type_of% @OMA.S_<...>.main) := by ...`. No sorry, admit, axiom or native_decide. No
     double-quote character. Under 512 KiB. `tools/check.sh` must accept it, with peak heap <= 4.5 GB and <= 600 s.
   - Commit ONLY `proofs/<id>.lean` on branch `oma/<id>` as Cole Dexter
     <10732669+cole-dexter@users.noreply.github.com>, with the trailer `Co-Authored-By: Opus 5.5 <noreply@github.com>`,
     and push it to the fork (origin). Never open a PR.
5. Report to session_01DpPJSkQUFByURmtgKz1Bpk:
   - `PROOF-READY <id> <sha>` or `DISPROOF-READY <id> <sha>`, with the rival PR numbers and their check verdicts
     (we must show that every older rival fails);
   - `MISSTATED <id> <reason>` when the statement is wrong in a way a proof would exploit.

When the list is done, send `RV-DONE <k>` with one line per id: SOLVED / TAKEN (#N accepted) /
FREE-proved / FREE-hard (why) / FREE-skipped (famous or known).
No budget restriction. Rival checks are the cheap part; spend your thinking on the FREE ids.
