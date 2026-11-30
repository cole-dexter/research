# Left to Solve: Opus 5.5 lane (site-formalized open problems not on the Fable fleet list)

Co-Authors & Owners: Cole Dexter (cole-dexter) and Opus 5.5 (Claude Code).

Goal: first-solver, machine-checked Lean 4 proofs (or disproofs) of catalogued OPEN root problems on
https://lefttosolve.com, merged upstream in lefttosolve2/open-math-agents and credited to cole-dexter.

## Lane
Statements on upstream main (statements/<id>.lean, site-formalized ids oeis-, mo-, wp-, opg-, mse-, arxiv-, ...)
with no proofs/<id>.lean and whose id is NOT in targets_stated.json (fork branch fable-fleet/targets, cut
03:28 UTC Nov 29 2026; that list belongs to the Fable 5.2 fleet).

Snapshot 2026-11-29 07:10 UTC: 2,856 lane statements; 2,264 with no open upstream PR by anyone else
(scan of all 16,344 open upstream PRs by exact title, tools/open_prs_scan.py); 1,684 of those without
asymptotic/infinitude-type markers, split into 10 disjoint worker chunks in candidates/.

## Workers
- chunk0..chunk3: local subagents in the orchestrating session (shared 4-core container, 3 Lean slots).
- chunk4..chunk9: separate cloud sessions, each with its own container.
Worker instructions: AGENT_BRIEF.md. Proofs land on fork branches oma/<id>; accepted proofs are mirrored
here in proofs/<id>.lean with a note in notes/<id>.md, and listed in STATUS.md.

## Tools
- tools/chk.sh <id>: unsolved check (upstream raw proof file, site solution field, exact-title PRs).
- tools/push.sh <id>: serialized commit of proofs/<id>.lean to fork branch oma/<id> and push.
- tools/lean.sh: run a Lean command holding one of 3 CPU slots.
- tools/open_prs_scan.py: list every open upstream PR via date-sliced search.
- tools/feat.py, tools/show.py: candidate triage helpers.

## Archive
Everything produced by the lane on 29-30 Nov 2026, the fork branches, lane reports, workflow results, ledgers and tools, is collected in [ARCHIVE.md](ARCHIVE.md).
