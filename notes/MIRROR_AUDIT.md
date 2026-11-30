# Mirror audit, 2026-11-30

Every work branch on the fork `cole-dexter/open-math-agents` (prefixes `oma/`, `fable-notes/`, `oma-proof/`,
`stmt/`, `wip/`, `fable-wip/`, `fable-fleet/`, `fable-worker-N`; about 720 branches) was compared file by file
against this repository. For each branch the files it adds or changes were listed (against its merge base with
upstream main, or its last commits where history is truncated) and matched by content.

Result: 215 files were not mirrored and have been copied in.

- `proofs/`: 115 Lean files (proofs and reductions as `<id>.lean`, statements as `<id>.statement.lean`).
- `notes/`: 27 notes, including the R(4,5) pipeline scripts under `notes/slice0-r45-pipeline/`.
- `wip/<branch>/`: 36 unfinished or scratch files, kept under the name of their branch. These are not
  checker-accepted results.
- `fleet/<branch>/`: 29 fleet files (target lists, briefs, W(3,14) pipeline sources).

Where this repository already held a file of the same name with different content, the copy here was kept
(it is the later, edited or upstream-merged version) and the branch version was not copied. Files by other
upstream authors that happen to sit on fork branches were not copied. Three branches with no history on the fork (two W(3,14)/W(3,15) handoff branches and one wip branch) were
copied whole: 8 further files under `fleet/` and `wip/`.
