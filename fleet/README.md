# Development tools and handoffs

This directory preserves research infrastructure and snapshots from earlier proof searches. For finished statements and replay instructions, use the [Lean guide](../proofs/README.md) and [checks guide](../checks/README.md).

- [Target lists and selection brief](targets/) record the questions under consideration at the time.
- [A123365 infrastructure](oeis-a123365/) accompanies the [working proof](../wip/oeis-a123365-main/).
- [W(3,14) handoff](w314-handoff/) contains the initial search and certificate tooling. The [single-leaf](w314-pipeline/PIPELINE.md), [multileaf](w314-pipeline-multileaf/PIPELINE.md) and [preset](w314-pipeline-presets/README_PRESETS.md) variants document different ways to generate and split certificates.
- [W(3,15) handoff](w315-handoff/) contains the model, search code and Lean emission scripts.

Some pipeline examples assume the original checkout layout or a particular upstream revision. Check the paths, input files and dependencies in the relevant guide before replaying a historical run.
