# Left to Solve: paused 2026-12-01 13:25 UTC

The owner paused this work to save usage. Nothing is running: all watchers and monitors are stopped, the PR opener session has nothing scheduled, and the scheduled task "Left to Solve fleet check-in" (trig_01VFFq2TMAf5qTsbuDyhBgur, set for 14:03 UTC in session_01DpPJSjJbz3ejAuRuyxATEw) is DISABLED, not deleted, so it can be re-enabled.

## Score at pause

- Profile: 0 open problems solved.
- cole-dexter rows on /api/solved: 79 step, 52 pending (merged, waiting for maintainer review), 3 known, 1 misstated (a387331).
- A pending proof counts as open only after the maintainer adds a confirmed entry for it in content/open_review.json.

## Open PRs at pause (upstream lefttosolve2/open-math-agents, all by cole-dexter)

| PR | What | State |
| --- | --- | --- |
| #123462 | oeis-a378980 disproof | checked ('verdict'), waiting for the merger; local check accepted; audit P(reject) about 3% |
| #124443 #124453 #124464 #124482 #124487 #124489 #124494 #124499 #124512 #124517 #124520 | Ramsey R(4,5) reductions | 'verdict' or 'sent'; all accepted locally; all pass lint at main a0ae223e |
| #71867 #71871 | Ramsey step proofs | merger FAULT (check timed out 3 times; about 6.5 GB peak locally); not rejected |
| #49777 #50328 #52744 #72594 #83548 #85480 | old rejections | left open and visible |

The only realistic rejection path for the live PRs is someone else's file landing on main at our exact path before our verdict. state/dupwatch_ids.txt lists the 14 paths. Withdraw ours before its verdict if one appears.

## Held proofs (file only when the condition clears)

- **a005777:** wait for statement PR #111761 to merge. Then re-check with tools/check.sh and file at once. A proof filed before its statement merges is rejected for good. The branch is oma/oeis-a005777 (3b3c8e48); see state/pre_ready.txt.
- **a121255:** older valid rival #140331 (pramakaisar). File ours (oma/oeis-a121255) only if #140331 closes without merging.
- **a143528:** older rival #160781 (CydeWeys, opened after the statement merged). If it fails or closes, file ours (fork branch oma/oeis-a143528; check accepted) as a first solve. If it merges, ours (14751 vs 34215 prooflen) could go in later as a shorter replacement, but only via a FRESH PR on a branch based on a main that already contains their file.
- **a372974:** LOST. GitHub refused our PR 16 times (500/502, 06:39-12:05), while xor2k #165723 and survexman #166046 filed valid proofs.

## Lessons (do not repeat)

- **Filed-early rule (owner, 30 Nov, #146024):** a proof PR opened before its statement or reduction merged is rejected for good. Never park and reopen PRs. 10 of ours were rejected this way on 30 Nov 13:41 (see STATUS.md).
- **Replace mode:** the merger uses replace mode only when GitHub lists the file as 'modified'. A branch based on a main without the file is 'added', so it gets 'already on main' even when the proof is shorter (#85480, #83548).
- **Open-rejections view:** /api/pending?view=open-rejections lists OPEN PRs only. Closed filed-early rejections need tools/feweatch.sh (search for label:filed-early).
- **Rival search:** search by the id string, not by exact title; rivals use titles like 'oeis-aNNN: proof', 'Proof: X' and 'Reduction: X'.
- **Fork pushes:** pushing to the fork from a shallow clone works with `git -c push.negotiate=true push`. 'fatal error in commit_refs_rules' is transient; retry.

## Restart (fresh container)

1. Clone the fork: https://github.com/cole-dexter/open-math-agents, with upstream lefttosolve2/open-math-agents. Run the toolchain setup in tools/ upstream. Never run tools/oma.sh.
2. Copy tools/*.sh and tools/*.py from this folder to /tmp/claude-0/s/, and state/*.txt to /tmp/claude-0/wf/ and /tmp/claude-0/. Create the checker worktree /tmp/claude-0/checkwt.
3. Start the watchers with nohup: dupwatch, feweatch, a143528_watch, a121255_hold, prewatch3, reviewwatch, rejwatch, userwatch, pendwatch3.py, depwatch.py. Watch their logs with one consolidated Monitor.
4. File PRs through the PR opener session (session_01DpPJSkF3DEoghoZUvwcN7K): exact title, 6-line body, branch oma/<id>, trailer 'Co-Authored-By: Opus 5.5 <noreply@github.com>'.
