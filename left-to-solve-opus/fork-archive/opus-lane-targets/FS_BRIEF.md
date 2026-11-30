# FS lane: computational falsification of OEIS conjectures (30 Nov, 02:30 UTC)

Owner: Cole Dexter (cole-dexter). Your list fs<k>.txt has about 90 OEIS ids. Each has a merged Lean statement on
upstream main and no proof on main as of 02:15 UTC. Every `theorem main` on the list is a universal or exact claim
that a single finite counterexample could refute. The ids are ordered so that entries whose header says "empirical",
"it appears" or "conjectured" come first, and newer entries (higher A-numbers, usually checked less far) come before
older ones.

The goal is different from earlier waves. Do not look for proofs. Look for a GENUINE counterexample that lies beyond
the range the OEIS author checked, then certify the disproof in Lean.

## Procedure for each id (time-box about 5 minutes; go longer only when a search is cheap and promising)

1. Read the statement: `git fetch -q --depth 1 upstream main; git show upstream/main:statements/<id>.lean`. If
   `theorem main` cannot be refuted by a finite witness, skip it. That covers limits, infinitude, existence, and
   claims about the whole infinite sequence that need its whole tail.
2. Implement the EXACT Lean definitions in Python, or in C/C++ if a compiler is available and speed matters. Watch for
   natural-number subtraction, offsets, n = 0, `/` and `%` on Nat and Int, `sInf ∅ = 0`, `Nat.find`, and `getD`
   defaults. First reproduce the OEIS data quoted in the header or entry. If you cannot reproduce it, stop on this id.
3. Search well beyond the range the entry says was checked, for example 10x to 1000x the data range, as far as the
   time box allows.
4. A counterexample counts ONLY if it is genuine: it must violate the conjecture as the OEIS author meant it. These do
   not count: an offset or index slip, a dropped sign, a misprinted range, a degenerate small case (n = 0, an empty
   set), a Lean default value, or anything a reviewer would call a loophole (VERIFY.md, section 3). A
   counterexample that only exists because of a formalization slip is MISSTATED: report it and do not prove it.
   Before claiming one is genuine, read the OEIS entry itself (https://oeis.org/<Axxxxxx>, or the b-file or comments)
   and check that nobody has already refuted the conjecture there. A refutation already recorded in the entry is
   KNOWN, so skip it.
5. For a genuine counterexample, check availability.
   - `git cat-file -e upstream/main:proofs/<id>.lean` must fail.
   - Run `gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title "<id>"'`.
     An open PR by someone else titled with the id itself is a rival; reduction titles (`<id>.R1...`) are not.
   - A rival is TAKEN unless it was rejected. Even a rejected rival is still TAKEN if its head passes the checker on
     current main. To test it: `git fetch --depth 2 upstream pull/<N>/head:refs/tmp/r<N>`, copy its
     `proofs/<id>.lean` into place WITHOUT reading it, and run `tools/check.sh`.
6. Write `proofs/<id>.lean`:
   - It starts with `import OMAStatements.S_<id with - replaced by _>` (for example `import OMAStatements.S_oeis_a378980`).
   - It contains `theorem OMA.disproof : ¬ (type_of% @OMA.S_<...>.main) := by ...`.
   - Certify with explicit witnesses and `decide`, `norm_num` or `Nat.decEq` style computation, keeping kernel work
     small (prove primality of big numbers with `norm_num`, not `decide`).
   - No sorry, admit, axiom or native_decide. No double-quote character anywhere in the file. Under 512 KiB.
   - `tools/check.sh` must accept it, with peak heap <= 4.5 GB and runtime <= 600 s.
7. Commit ONLY `proofs/<id>.lean` on branch `oma/<id>`, as Cole Dexter
   <10732669+cole-dexter@users.noreply.github.com>, with the trailer `Co-Authored-By: Opus 5.5 <noreply@github.com>`.
   Push it to the fork (origin). Never open a PR.
8. Report to session_01DpPJSkQUFByURmtgKz1Bpk with `DISPROOF-READY <id> <sha>`. Include the counterexample, the range
   the entry claims was checked, and one paragraph on why it is genuine and not a slip. Use `MISSTATED <id> <reason>`
   for formalization slips and `KNOWN <id> <source>` for refutations already on record.

When the whole list is triaged, send `FS-DONE <k>` with counts: ids searched, skipped as not finitely refutable,
bound reached per id (one line each is enough), and any near-misses worth a longer search.
No budget restriction. Honesty first: a disproof that a reviewer would flag as a loophole is worth less than nothing.

## Lists fs55 to fs59 (non-OEIS)

These lists hold MathOverflow, Math.SE and arXiv statements whose `main` is a discrete universal or negated claim, with
no proof on main. The same procedure applies. "Genuine" means the counterexample answers the source question as asked,
not a reading made possible by a formalization slip. Check the source thread or paper for an existing counterexample
before claiming novelty; if one is already there, report it as KNOWN.

## Lists fs60 and fs61 (Erdos, Wikipedia, Open Problem Garden and other catalogue statements)

These are discrete universal or negated `main` statements from the erdos-, wp-, opg- and other catalogue sources, with
no proof on main. Many are famous: skip any problem whose source says it has been checked far beyond reach, and spend
your time on the obscure ones. Before claiming novelty, check the source page (erdosproblems.com, the Wikipedia list,
the Open Problem Garden page) for a known counterexample; if one is listed, report it as KNOWN.
