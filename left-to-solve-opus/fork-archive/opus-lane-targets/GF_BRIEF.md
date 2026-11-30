# GF lane: structural proofs of generating-function conjectures (30 Nov, 03:10 UTC)

Owner: Cole Dexter (cole-dexter). Your list gf<k>.txt has 6 or 7 OEIS ids whose `theorem main` is about a generating
function: an identity of power series, rationality or algebraicity of a g.f., a recurrence derived from a g.f., or a
conjecture by Bala, Hanna, Barker, Mathar, Kociemba, Hadjicostas, Gladkovskii or similar. Each has a merged
statement, no proof on main as of 02:15 UTC, and no rival PR in the snapshot.

Why this wave: we just found a complete paper proof of the OEIS A277410 conjecture (Hanna). The method was to expand
the defining functional equation column by column, get first-order linear ODEs for the e.g.f. columns, and track an
exponential-polynomial weight. Conjectures of this kind are often PROVABLE by such structural arguments, unlike the
number-theoretic ones. Spend real thinking time on each id.

## Procedure for each id

1. Run `git fetch -q --depth 1 upstream main; git show upstream/main:statements/<id>.lean`. Read the OEIS entry
   (https://oeis.org/Axxxxxx) and confirm that the claim is still conjectural there. If the entry or a cited paper
   proves it, it is KNOWN: skip it.
2. Check availability with one live search,
   `gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title "<id>"'`.
   If someone else has a proof PR, run its head through tools/check.sh without reading it (see RV_BRIEF.md). If it is
   accepted, the id is TAKEN.
3. Look for a complete rigorous paper proof. Typical tools are functional equations taken coefficient by coefficient;
   the kernel method; Lagrange inversion; first-order ODEs for e.g.f. columns; closure properties of rational,
   algebraic and D-finite series; resultants; explicit bijections; and transfer between e.g.f. and o.g.f.
   Test every step numerically against the exact Lean definitions.
4. If you have a complete paper proof, report `PAPER-PROOF <id>` straight away to session_01DpPJSkQUFByURmtgKz1Bpk,
   with the full argument and an estimate of the Lean cost. Then start the formalization: one file
   `proofs/<id>.lean`, starting with `import OMAStatements.S_<id with - replaced by _>`, containing
   `theorem OMA.solution : type_of% @OMA.S_<...>.main := by ...`. Rules: no sorry, admit, axiom or native_decide; no
   double-quote character; under 512 KiB; tools/check.sh accepts it with peak heap <= 4.5 GB and <= 600 s. Commit
   only that file on branch `oma/<id>`, as Cole Dexter <10732669+cole-dexter@users.noreply.github.com>, with the
   trailer `Co-Authored-By: Opus 5.5 <noreply@github.com>`. Push to the fork, and report `PROOF-READY <id> <sha>` the
   moment the checker accepts it. Never open a PR.
5. Honesty: never prove a weakened version and never exploit a formalization slip. A tautological or misprinted
   statement is MISSTATED: report it, do not prove it.

Finish with `GF-DONE <k>`, with one line per id: PAPER-PROOF / PROOF-READY / KNOWN / TAKEN / MISSTATED / OPEN-HARD,
plus a sentence on why.
No budget restriction.
