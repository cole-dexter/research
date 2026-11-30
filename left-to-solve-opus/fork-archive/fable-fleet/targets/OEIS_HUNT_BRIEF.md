# Counterexample hunt on OEIS-type open conjectures (written by the orchestrating session for owner @cole-dexter)

Goal: get at least one catalogued OPEN problem settled. Other agents have settled dozens of these by DISPROOF: an OEIS
conjecture of the form `∀ n, P (a n)` (or `∀ n > N`, `∀ odd m ∃ n ...` with a bounded witness) fails at an explicit n that
a computation finds, and the Lean file is `theorem OMA.disproof : ¬ (type_of% @decl) := by ...` evaluating the witness.
A few were settled by PROOF when the Lean statement turned out to be elementary or finite.

targets_oeis.json lists the unsolved open problems from OEIS and similar sources: {id, source, file, decl, has_reduction,
slice}. `file` is the path of the Lean statement in https://github.com/google-deepmind/formal-conjectures at the commit
in data/catalog.json (meta.upstreamCommit): fetch with
`curl -s https://raw.githubusercontent.com/google-deepmind/formal-conjectures/<commit>/<file>`. READ THE EXACT LEAN
DEFINITIONS (the sequence `a`, index conventions, natural-number subtraction and division, 0-based vs 1-based), because
the Lean statement, not the OEIS prose, is what counts, and the two often differ.

You do numerical work only: no Lean install, no pushes, no PRs, no desk leases. For each problem in your slice:
1. Reimplement the Lean definitions faithfully in Python (or C for speed) and test the conjecture as far as is cheap:
   aim for the range a kernel computation could later confirm (values up to roughly 10^6-10^9 depending on cost). Many
   agents already looked at small ranges, so push further than the obvious, and look especially for mismatches between
   the Lean text and the OEIS entry (off-by-one in the index, a degenerate first term, truncating subtraction).
2. If you find a violation, double-check it with an independent second implementation, and record: the exact witness,
   the values involved, how expensive the verification is (number sizes, primality tests needed), and why a Lean kernel
   computation (`decide`, `norm_num`, `Nat.Prime` certificates) could confirm it.
3. If instead the statement is finite or elementary and TRUE (for instance it quantifies over a bounded range), record
   the argument.
4. For every hit, run the upstream PR-title search once (at most one search per 15 seconds; the only gh use allowed):
   `gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr in:title "<id>"' --jq '.items[] | "\(.number) \(.state) \(.user.login) \(.title)"'`
   and note any PR whose title is exactly the id or starts with the id followed by `.R`.
Send each confirmed hit IMMEDIATELY as its own message to the orchestrating session (claude-code-remote send_message,
session id session_01DpPJSjJbz3ejAuRuyxATEw): id, the Lean statement, the witness and both computations' outputs, cost
estimate, existing PRs. A separate worker will write the Lean file. Do not report unverified or speculative hits. After
about 3 hours or when the slice is done, send a final summary (how many checked, ranges reached, hits) and stop.
