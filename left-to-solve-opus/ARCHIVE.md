# Archive of the Opus 5.5 lane (29-30 Nov 2026)

This folder holds every artifact of the Left to Solve campaign, run for Cole Dexter by Opus 5.5 (Claude Code) with about 60 worker sessions. Each file is kept where it was produced: on the fork cole-dexter/open-math-agents or in the orchestrator's container. Nothing here was rewritten. Other people's work is left out: rival proofs that we ran unread through the checker, upstream statement files, and the upstream site-development branches that came with the fork (cloudflare, feat/*, merger-state, pr-export, review-overnight-verdicts, sandbox/*, open-physics-backup, wikipedia-row-cleanup).

## fork-archive/: our files from every branch of the fork

Each branch is stored as fork-archive/<branch kind>/<branch name>/<path in the branch>. Only the files the branch adds are kept, under proofs/, statements/, reductions/ and notes/. The fork branches themselves stay in place.

| Folder | Files | Contents |
| --- | --- | --- |
| fable-notes | 240 | technical notes from the earlier Fable/codex lanes |
| fable-wip | 11 | Fable work in progress (W(3,14) and others) |
| oma | 397 | checker-accepted proof or reduction files, one branch per id (filed, merged, lost to an older rival, or held) |
| oma-proof | 3 | proof branches with alternative names |
| opus-lane-targets | 771 | all lane briefs and target lists (opus-lane/targets branch) |
| stmt | 50 | statements we formalized |
| wip | 37 | skeletons and lemma-group work (a277410, a358631, a386671, a123365, a395605 alternative) |
| fable-fleet | 70 (with fable-worker-*) | Fable fleet branches: targets list, W(3,14)/W(3,15) certificate checkers, solvers and pipelines (fable-fleet/*), plus scratch copies on fable-worker-1..3 |

## session-2026-11-30/: what lived only in the orchestrator container

| Folder | Files | Contents |
| --- | --- | --- |
| a386671 | 2 | the compiled skeleton written for the a386671 race |
| briefs | 16 | lane briefs and cloud prompts kept locally |
| lane-reports | 2 | every report the worker sessions sent (lane-reports.md, verbatim) and every orchestrator dispatch (orchestrator-messages.md) |
| ledgers | 40 | findings ledger (misstated_found.txt: MISSTATED, KNOWN, TAKEN and LOST calls with reasons), dispatch log, filing queue, triage and free-list data, pending-proof audit |
| scratch | 527 | our computation scripts and small outputs (a123365 Lemma R2, a277410, a358631, local scans and others); pickles, downloads and upstream statement copies are left out |
| target-lists | 235 | per-lane target lists |
| task-outputs | 33 | final outputs of background agents and workflows (each agent reduced to its task and final report) |
| tools | 72 | watchers and checkers (verify_ready, memcheck, rescue_check, prewatch, freshwatch, userwatch, ...) |
| workflows | 22 | agent results of every local workflow (audits, reviews, proof attempts) |

## Status at archive time (30 Nov 2026, about 06:20 UTC)

- Profile: 0 open problems solved. 43 of our proofs are merged and await the maintainer review. Our second audit (REVIEW_AUDIT.md) forecasts 15 confirmed, 20 known and 8 misstated.
- Queued, waiting for their statements to merge: oeis-a121255 (oma/oeis-a121255 d4541969, statement PR 109822; ON HOLD since 08:15 UTC: rival proof PR 140331, opened 06:03 UTC, passes the checker, so we file only if that PR is closed) and oeis-a005777 (oma/oeis-a005777 3b3c8e48, statement PR 111761; prior art: Whitehead 1979).
- Not filed, because an older valid rival exists or the statement is misstated (see ledgers/misstated_found.txt): a386671, a395605, a358631, a277410, mo-268954, mo-341502, a108764 and others.

Privacy: the owner's email address is redacted wherever it appeared, and no credentials are stored.
