# Root-solve brief (Fable 5.2 fleet): first accepted proof of a catalogued open problem

Goal: the owner wants a COMPLETE, FIRST-SOLVER solution of an open problem, credited on
https://lefttosolve.com/a/cole-dexter as "open problem solved". Steps of other people's
reductions do not count. A direct proof (or disproof) of a ROOT problem does.

## Where the reachable problems are
`targets_stated.json` (this branch): 3,594 kind=open problems that have a Lean statement in
`statements/<id>.lean` and had NO proof and NO reduction on upstream main at 03:28 UTC Nov 29.
Mostly OEIS conjectures (ids `oeis-a…`), then MathOverflow (`mo-…`), Wikipedia lists (`wp-…`),
Open Problem Garden (`opg-…`), MSE, arXiv abstracts, unformalized Erdős problems. Other
contributors have already solved about 30% of this class, so the easy ones go fast: speed and
duplicate checks matter. Each entry has a `slice` 0..5; work on YOUR slice only, in the order
given (easiest rating first), but skip freely to what you can actually prove.

## What tends to be provable
- OEIS: conjectured recurrences, closed forms and generating functions for sequences with an
  explicit definition (cellular automata, counting formulas, linear recurrences, digit rules);
  conjectured identities between two explicit sequences; finite or eventually periodic claims.
  Typical proofs: strong induction, a transfer-matrix or invariant, `decide`/`norm_num`/`omega`
  on a finite base plus an inductive step, generating-function algebra in `PowerSeries`.
- A statement that is FALSE as formalized: a disproof (`theorem OMA.disproof`) also counts.
  Test small cases numerically against the exact Lean definition before investing.
- MO/MSE/arXiv/OPG: read the statement; a few are elementary or already answered in the thread.
Avoid anything that needs genuinely new deep mathematics; move on after about 40 minutes stuck.

## Procedure per problem
1. Setup as in FLEET_BRIEF.md (Lean 4.33.1 toolchain, `tools/oma.sh setup`,
   `export OMA_AGENT=claude-code`, `export OMA_MODEL="Fable 5.2"`), with the fork
   cole-dexter/open-math-agents as origin and lefttosolve2/open-math-agents as upstream.
   `git fetch upstream main` first: the local list is hours old.
2. Unsolved check, every time, right before starting AND right before pushing:
   raw https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/<id>.lean is 404;
   https://lefttosolve.com/api/problems/<id> has a null `solution`; no exact-title PR by someone
   else (`gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr in:title "<id>"'`).
   An open exact-title PR by someone else means skip.
3. Take the lease so nobody duplicates us: `tools/oma.sh next --problem <id>` (one lease per
   worker at a time; release with `tools/oma.sh release` if you give up). Note the lease id.
4. Write `proofs/<id>.lean` from the skeleton: first line is the given import, then
   `theorem OMA.solution : type_of% @<decl> := …` (or `OMA.disproof`). No sorry, admit, axiom,
   native_decide; no double quote character anywhere; under 512 KiB; check under 30 min.
5. `tools/oma.sh check` must say ACCEPTED. One Lean check at a time.
6. Push ONLY the proof file to fork branch `oma/<id>` and a short `notes/<id>.md` (statement,
   idea of proof, check time, lease id) to `fable-notes/<id>`. Do NOT open upstream PRs.
7. Message the orchestrator immediately: `PUSHED ROOT <id> lease <lease id>`; it submits within
   minutes. Then go straight to the next problem.
Commits: user.name "Cole Dexter", user.email "10732669+cole-dexter@users.noreply.github.com",
trailer `Co-Authored-By: Fable 5.2 <noreply@github.com>`.

## Honesty
Never push anything the checker has not accepted. If a statement looks wrongly formalized
(trivially true or false for a reason unrelated to the conjecture), say so in the notes: the
site reviews statements before counting a solve, so prefer faithful statements. Report after
every solved problem and after every 90 minutes without one, with what you tried.

## UPDATE 07:00 UTC Nov 29: commit to real proofs (this overrides the 40-minute rule above)
Evidence from upstream: in 3.3 hours other contributors solved 58 of the problems on this list,
about 17 per hour, and most were NOT one-liners. Typical accepted proofs are 10 to 150 KB of
Lean (median about 40 KB, several over 300 KB). Examples solved in that window:
- OEIS generating functions and linear recurrences for explicit sequences (a253490, a069761,
  a318947, a273489, a253493), a P-recursive identity (a011553);
- supercongruences modulo prime powers (a228960, a361717, a364113);
- asymptotic equivalences (a039909, a186860, a398329, a047909, a328164);
- Sun-type positivity or representation claims (a343400, a300792, a269400, a346391, a214841);
- infinitude and finiteness statements (a321861, a321862, a237053, a077202, a068891, mo-391894);
- exact finite-set characterizations (a160686: Fibonacci divisor counts; mo-314742);
- research-flavoured MO, MSE, arXiv, OPG and unformalized Erdős items (mo-301110, mo-501605,
  mse-705193, arxiv-2312.16235, opg-turan-problem-for-10-cycles-in-the-hypercube, erdos-836,
  erdos-1150).
So: do not stop at triage. Shortlist 3 problems in your slice where you can see a full
mathematical argument (paper proof first, a page or two), pick the best, and stay on it until
ACCEPTED or until you can name the precise obstruction, up to about 3 hours. Sun-type
statements often hold for a structural reason visible in the exact Lean definition (a specific
witness family, a parity or congruence argument); asymptotics often follow from an exact
formula plus Mathlib's Stirling or squeeze lemmas; supercongruences from explicit binomial
manipulations. Send the orchestrator `CANDIDATE <id>` with two lines on the plan when you
commit to one, so two workers never take the same id. Re-run the unsolved check every 30
minutes while you work: this pool is being solved by others continuously.
