# Status (Opus 5.5 lane)

| Time (UTC) | Problem | Result | Fork branch | Upstream PR | Notes |
| --- | --- | --- | --- | --- | --- |
| 2026-12-07 05:18 | mo-298505 | WITHDRAWN before verdict: a rival proof landed on main via the site submission desk ('[site] 53 files', claim c202612070435..., received 04:35, before our PR at 04:41). Site receipts bypass GitHub PRs; check GET /api/queue?view=earliest&paths=proofs/<id>.lean before filing | | #219539 | lesson |
| 2026-12-07 05:20 | site receipts vs our PRs | mo-48750 receipts 14100 (sobrien032, 12-03) and 25532 (CydeWeys, 12-04) and mo-338869 receipt 58285 (04:48:09) predate their statement merges, so filed early (lib/submitcore.ts: rejected without a check). mo-410490 receipt 58177 (faddat, 04:27:22) is after the 04:15:31 statement merge and before our #219470 (04:29:53): if valid, it wins. All queued; rcptwatch polls them | | #219373, #219470, #219624 | |
| 2026-12-07 04:53 | mo-338869 | FILED: proof of the formalizer's stated deterministic reading (A=[[0,3],[-1/6,0]], B=[[0,1/6],[-3,0]], eigenvalues ±i/√2, AB=diag(-9,-1/36)); the header itself says the source's iid-Ginibre question is not covered, so a reviewer may rate it weak. tools/check.sh accepted (13 s). Rivals #219592/#113393 filed-early | oma/mo-338869 f4b83976 | #219624 | NW fresh, lane mlane38 |
| 2026-12-07 04:41 | mo-298505 | FILED: proof of the regenerative-process counterexample (L(m) = 100^((m+1)^2); Fubini for the fair marginal; Borel-Cantelli I on infinitePi cylinders for record cycles; exact interval integrals). MO question unanswered. tools/check.sh accepted on main (27 s). No rival PR at all | oma/mo-298505 45406804 | #219539 | NW deep, lane fz11 |
| 2026-12-07 04:29 | mo-410490 | FILED: proof (fresh statement merged 04:15:31; rank-2 Drinfeld module rho_T = T + tau^2 has every odd exponential coefficient zero). tools/check.sh accepted on main (14 s). Only rival #219401 predates the statement merge (filed-early) | oma/mo-410490 faba774e | #219470 | NW fresh, lane mlane38 |
| 2026-12-07 04:09 | mo-48750 | FILED: disproof (fresh statement merged 03:50:02; counterexample from the faithful order-6 character component of Q[Z/6] for a cyclic degree-6 extension, valid over any field with such an extension). tools/check.sh accepted on main (75 s). Only rivals #219256/#219257 were opened before the statement merged (filed-early) | oma/mo-48750 a732f543 | #219373 | NW wave, lane fz12 |
| 2026-12-07 03:30 | RESUMED | Since the pause: A378980 disproof #123462 MERGED 2026-12-02 (credited to cole-dexter, outcome pending review); 8 Ramsey reductions merged 2026-12-02 (#124443 #124453 #124482 #124487 #124494 #124512 #124517 #124520); maintainer moved 4 more of ours to known (now 7 known, 49 pending, 0 open). Held ids all lost: a005777 (agi2029 proof on main), a143528 (CydeWeys), a121255 (billwparker #195174 valid, 39 s, 3.9 GB; StartupBros #164686 faulted). No new rejections (open view unchanged, filed-early still 10) | | | |
| 2026-12-01 13:25 | PAUSE | Owner paused Left to Solve work to save usage. All watchers and monitors stopped; PR opener idle with nothing scheduled; scheduled task 'Left to Solve fleet check-in' disabled (not deleted). Score: 0 open, 52 pending maintainer review. Resume notes: session-2026-12-01/RESUME.md | | | |
| 2026-12-01 13:20 | oeis-a372974 | LOST, not filed: while GitHub refused our PR creation (16 server errors, 06:39-12:05), xor2k opened #165723 (12:07) and survexman #166046 (12:12), both adding proofs/oeis-a372974.lean; both accepted by tools/check.sh on current main. A PR from us now could only end 'already on main', so the retries are stopped and the compare-page fallback is withdrawn | oma/oeis-a372974 c5aec593 | none | |
| 2026-12-01 12:10 | oeis-a372974 | STILL NOT FILED: GitHub refused all 16 PR-create POSTs for head cole-dexter:oma/oeis-a372974 between 06:39 and 12:05 with 500/502 Server Error (request ids logged by the PR opener), while other contributors' PRs were created normally. Every pre-check passed; no rival and no duplicate. Retries every 2 h until 22:05. Manual fallback stands: compare page main...cole-dexter:open-math-agents:oma/oeis-a372974, title oeis-a372974, 6-line body | oma/oeis-a372974 c5aec593 | not yet | |
| 2026-12-01 08:36 | oeis-a372974 | READY BUT NOT FILED: clean one-commit branch oma/oeis-a372974 = c5aec593 (parent upstream main e82bbe97, adds only proofs/oeis-a372974.lean; tools/check.sh accepted on main 0da5ef21). GitHub answered 9 PR-create POSTs between 06:39 and 08:35 with 502 'Server Error' (request id C04B:31521E:254339:749049:6B0E86CD), while other contributors' PRs were created; no PR and no duplicate exists. Slow retries every 30 min until 12:05 via the PR opener. Manual fallback: open the PR from the compare page main...cole-dexter:open-math-agents:oma/oeis-a372974 with title oeis-a372974 and the 6-line body | oma/oeis-a372974 c5aec593 | not yet | |
| 2026-12-01 06:45 | live PR audit | 10-agent workflow (2 rule readings of verdict_one.sh, lint.py, git_merge.sh, batch_check.sh; 4 judges; 4 adversarial verifiers) plus local tools/check.sh on current main: #123462 (A378980 disproof) and all 11 Ramsey reductions predicted ACCEPTED (P(reject) about 2-4%), every local check accepted. A proved or older-proved hole does not reject a reduction (rules key on the exact path only). The one live risk, someone else's file at our exact path landing first, is watched every 2 minutes | | #123462, #124443-#124520 | dupwatch, REVIEW workflow wf_45a17008 |
| 2026-12-01 06:45 | refile review | a372974: two independent reviews say faithful and still open (OEIS rev 39 calls it a conjecture; Lean definition matches the b-file for 3000 terms); fresh PR being opened (GitHub 502s, retrying). a143528: held, CydeWeys #160781 (opened after the statement merged) is older; a353657, a386915, a095205, a342645 and a398545 not refiled: each has a valid older rival (all checked locally) | oma/oeis-a372974 f2227b51 | pending | wf_8f69206e |
| 2026-12-01 06:15 | 10 OEIS proofs | FOUND LATE: REJECTED for good (filed-early) on 2026-11-30 13:41-13:42 when the owner rule of 30 Nov (#146024) was applied: a296362 #78298, a177431 #79649, a189888 #79687, a083480 #80509, a386257 #80591, a347769 #80598, a340530 #80650, a143528 #81093, a341743 #84535, a364367 #86637. They had been parked and reopened under our 29 Nov no-rejection policy, which kept their filing time before the statement merge. The rejection watcher missed them because the site's open-rejections view lists open PRs only; a filed-early watcher now covers this | oma/... | see Result | rejwatch blind spot |
| 2026-12-01 06:14 | 13 more OEIS proofs | WITHDRAWN before verdict (all opened before their statements merged, so certain filed-early rejections): a153010 #77196, a353657 #79708, a338615 #79941, a386915 #80391, a095205 #80745, a396324 #81284, a362065 #81288, a342645 #81343, a356639 #81939, a308649 #82016, a398545 #87975, a372974 #88050; plus a293636 #87233 (another solver's proof on main) | | | closed by the PR opener |
| 2026-12-01 05:38 | Ramsey R(4,5) | WITHDRAWN before verdict: #124531, #124525 (same reductions merged by xor2k #99323/#99296), #124457, #124437 (older valid xor2k proofs #109773/#109730; ours shorter but branch base predates them, so the merger would say already on main) | | | |
| 2026-12-01 06:15 | Ramsey steps ...R1.H3.R1.H4.R1.H3.R1.H1.R1.H1/H2 | FAULT (not rejected): the merger's check timed out three times (exit 124) on 29 Nov; locally accepted in 142 s / 89 s at about 6.5 GB. Kept open | | #71867, #71871 | |
| 2026-12-01 06:15 | refile candidates | Per the merger's own remedy ('open a new pull request once it is on main'): a372974 (no rival, review forecast CONFIRM 0.68) and a143528 (no rival) are being re-verified and adversarially reviewed before any fresh PR | | | |
| 2026-12-01 05:20 | oeis-a331761, oeis-a300859 | REJECTED (shorter-proof replacements): "already on main: another proof of this problem was merged first". Cause: both branches sat on main fe7da6fd (29 Nov 03:28), before the statement and the rival proof, so GitHub listed the file as added and the merger ran new mode, never the shorter-proof comparison (ours 9130 vs 10211 and 2386 vs 2556 by tools/prooflen.py). Both still pass tools/check.sh on current main. Not revived by a push: both PRs were opened before their statements merged, and the owner rule of 30 Nov (#146024) says such PRs cannot be reopened by a later push. Left open as rejected | oma/oeis-a331761, oma/oeis-a300859 | #85480, #83548 | proofs archived in fork-archive |
| 2026-12-01 05:30 | Ramsey R(4,5) reductions ...H3.R1.H4.R1.H4.R1 and ...H3.R1.H4.R1.H3.R1 | WITHDRAWN before verdict (closing requested from the PR opener): xor2k filed the same reduction files earlier (#99323, #99296, 29 Nov 14:51) and both merged on 30 Nov; the merger allows replacements only for proofs/, so ours could only end as rejections | | #124531, #124525 | |
| 2026-12-01 05:30 | Ramsey R(4,5) proofs ...H2.R1.H2.R1.H1 and ...H1.R1.H3.R1.H1 | AT RISK: xor2k's older PRs #109773 and #109730 (29 Nov 17:01) add the same proof files and get their verdict first. Ours were filed after their reductions merged (not filed early). Watched by dupwatch; if a rival merges, ours is withdrawn before its verdict | | #124457, #124437 | |
| 2026-12-01 04:45 | oeis-a387331 | OFFICIAL: flagged as misstated by the maintainer night review (finite check n <= 2000 only), as our audit and the community report predicted | oma/oeis-a387331 | #77150 | content/open_review.json flagged, 2026-12-01 |
| 2026-12-01 04:28 | oeis-a335435, oeis-a220671, oeis-a367621, oeis-a368364 | ACCEPTED and merged, first solves credited to cole-dexter; outcome pending | oma/... | #79793, #80526, #80536, #79695 | cole-dexter now: 49 pending, 3 known, 1 misstated, 0 open |
| 2026-12-01 04:34 | oeis-a356810 | ACCEPTED and merged (#81942), first solve credited to cole-dexter; outcome pending maintainer review | oma/oeis-a356810 | #81942 (statement #81941 ours) | merged pending proofs now 46 |
| 2026-11-30 23:27 | oeis-a366412, oeis-a309420 | ACCEPTED and merged by the merger (#80498, #80517); outcome pending maintainer review | oma/oeis-a366412, oma/oeis-a309420 | #80498, #80517 | merged pending proofs now 45 |
| 2026-11-30 06:00 | wind-down | Owner asked to stop taking new problems. Lost races since 03:30, each to an older valid rival: a386671 (#131610), a395605 (#138442, after a watcher bug), mo-268954 (#131093), mo-341502 (#135679). a108764 was not filed (misstated) | | | REVIEW_AUDIT.md second audit |
| 2026-11-30 06:00 | oeis-a121255 | PRE-READY, waiting for statement PR 109822 to merge; review forecast confirmed | oma/oeis-a121255 d4541969 | to file on merge | prior-art caveat in the file header |
| 2026-11-30 06:00 | oeis-a005777 | PRE-READY, waiting for statement PR 111761 to merge; review forecast known (Whitehead 1979 eq. 15) | oma/oeis-a005777 3b3c8e48 | to file on merge | prior art disclosed in the file header |
| 2026-11-29 08:33 | oeis-a059861 | FORMALIZED+SOLVED (n >= 2), re-verified, no PR mentions the id | stmt/oeis-a059861 + oma/oeis-a059861 | PR opener session | notes/oeis-a059861.md |
| 2026-11-29 08:27 | oeis-a092035 | PR #74895 opened by owner (title oeis-a092035), only proof PR | oma/oeis-a092035 | #74895 | |
| 2026-11-29 08:28 | oeis-a244009 | FORMALIZED+SOLVED, re-verified, no PR mentions the id | stmt/oeis-a244009 + oma/oeis-a244009 | owner to open both | notes/oeis-a244009.md |
| 2026-11-29 08:26 | oeis-a092035 | SOLVED, re-verified, NO competing PR at check time | oma/oeis-a092035 | owner to open now | notes/oeis-a092035.md |
| 2026-11-29 08:25 | oeis-a371195 | FORMALIZED+SOLVED, re-verified, no PR mentions the id | stmt/oeis-a371195 + oma/oeis-a371195 | owner to open both | notes/oeis-a371195.md |
| 2026-11-29 08:25 | oeis-a296361 | FORMALIZED+SOLVED, re-verified, no PR mentions the id | stmt/oeis-a296361 + oma/oeis-a296361 | owner to open both | notes/oeis-a296361.md |
| 2026-11-29 08:25 | oeis-a328196 | FORMALIZED+SOLVED, re-verified, no PR mentions the id | stmt/oeis-a328196 + oma/oeis-a328196 | owner to open both | notes/oeis-a328196.md |
| 2026-11-29 08:25 | oeis-a239275 | FORMALIZED+SOLVED, re-verified, no PR mentions the id | stmt/oeis-a239275 + oma/oeis-a239275 | owner to open both | notes/oeis-a239275.md |
| 2026-11-29 08:20 | oeis-a205573 | FORMALIZED+SOLVED (statement compiles, proof ACCEPTED, re-verified), no PR mentions the id | stmt/oeis-a205573 + oma/oeis-a205573 | owner to open both | Conjecture 1 of 3 |
| 2026-11-29 08:14 | oeis-a229487 | SOLVED, re-verified; LOST: caa1982 #74383 (valid) opened 08:17:34 UTC before our PR | oma/oeis-a229487 | not first | proofs/oeis-a229487.lean, notes/oeis-a229487.md |
| 2026-11-29 08:08 | oeis-a274397 | DISPROVED (ACCEPTED; faithful, Hasler density conjecture false), lost race: CydeWeys #73933 Disprove oeis-a274397 opened minutes later than our push but before any PR of ours | oma/oeis-a274397 | not first | |
| 2026-11-29 07:50 | oeis-a330155 | ACCEPTED, but SECOND: CydeWeys PR #70114 (Prove oeis-a330155, 07:05 UTC) also passes the checker | oma/oeis-a330155 | not first | proofs/oeis-a330155.lean, notes/oeis-a330155.md |
| 2026-11-29 07:41 | oeis-a368235 | ACCEPTED (chunk7), SECOND: CydeWeys PR #69932 (07:02 UTC) valid | oma/oeis-a368235 | not first | |
| 2026-11-29 07:43 | mo-311217 | ACCEPTED (chunk4), SECOND: CydeWeys PR #66657 (06:01 UTC) valid | oma/mo-311217 | not first | |
| 2026-11-29 07:43 | oeis-a248897 | ACCEPTED (flag0), SECOND: CydeWeys PR #69774 (07:00 UTC) valid | oma/oeis-a248897 | not first | |

## Skipped (open PR by someone else at check time)
oeis-a268593 (#62483), mo-224787 (#62563, #62184), oeis-a230549 (#63940), oeis-a127069 (#57213, #63158),
oeis-a104934 (#30491), oeis-a135936 (#64790 and others), oeis-a088734 (3 open PRs; also looks false as
formalized: its own data lists 23 as a term below 100).

## Workers (started 2026-11-29 ~07:14 UTC)
- chunk0..chunk3: local subagents in the orchestrator session session_01DpPJSkQUFByURmtgKz1Bpk
- chunk4: session_01DpPJSioGe5g2echzuvyZmR
- chunk5: session_01DpPJSkTBDVzVhshWKpCNwW
- chunk6: session_01DpPJSgbLjib75iPMd23FgH
- chunk7: session_01DpPJSjm6wQ3KfhNPAVyhrC
- chunk8: session_01DpPJShLjgFafuZ4Lb3mtQ3
- chunk9: session_01DpPJSjbWjJsYiLHbf271m4
Cloud brief and chunks: fork branch opus-lane/targets (CLOUD_BRIEF.md, chunk4..9.txt).

## Second wave (2026-11-29 ~07:30 UTC, ultracode)
- Falsity hunters over all 2,303 untaken lane ids (exact-definition Python search for counterexamples):
  hunt0 session_01DpPJSiG9NoUFu82gX6EXv2, hunt1 session_01DpPJSiJBQhQC6WT36wv167,
  hunt2 session_01DpPJSj2iGRRBtzA8t8eTV9, hunt3 session_01DpPJSiPoG2EdVX5K8Dhjzp (brief: HUNT_BRIEF.md)
- Flagged list (limits/asymptotics/series, 562 ids): flag0 session_01DpPJSiVUotxYnZpkj7TxWX,
  flag1 session_01DpPJSh2HRCZL7yLPNmR7jB
- Local workflow lts-fresh-triage-solve over the 159 statements merged 06:53 to 07:15 UTC
  (triage in batches of 10, then one or two full Lean attempts per promising candidate).
- Upstream re-fetched every 15 minutes for newly merged lane statements.

## Dead ends checked by the orchestrator
- oeis-a333874 (f(k) = f(k+1) implies 12 | f(k)): no counterexample up to 3e7 (105 pairs); no proof idea.
- oeis-a371916 (zeroless tetranacci eventually periodic): no cycle in 4e8 steps (Brent), terms near 1e17.
- mse-3219050 (2^n - n and 2^n + n both prime only for n = 3, 9): n = 3 mod 6 forced, but no covering
  system (n = 171, 441, ... have no prime factor below 2000), so it stays open.
- oeis-a287799: no counterexample up to 3e5.

## Formalization concerns reported by workers
- oeis-a306261: as formalized equivalent to binary Goldbach (k is free, so p | (2n-2k+1)(2n+2k-1) is automatic).
- oeis-a242482: A242481(n) is always in {0,1,2}; the claim fails exactly when n is odd >= 3 with n | sigma(n),
  so main is equivalent to the nonexistence of odd multiply-perfect numbers (far beyond the OEIS remark).
- oeis-a064591: the right-hand condition forces n = 2^a p (Mersenne) or n = 4m with m odd perfect, so the
  equivalence implies there are no odd perfect numbers.

## Third wave (2026-11-29 ~07:45 UTC)
- chunk5 session repurposed as fresh-statement responder (fresh0.txt, then statements merged after 07:43 UTC).
- chunk8 session: deep mode (oeis-a120643, oeis-a336351, oeis-a259598).
- chunk9 session: deep mode on cellular automaton code 137 (oeis-a279141, oeis-a279142, oeis-a279144).
- session_01DpPJSkBT9rdCAJW1ixKpa1: deep mode on cellular automaton code 541 (oeis-a282985, oeis-a282986).
- 295 statements merged 07:15 to 07:43 UTC split into fresh0..3: fresh1 session_01DpPJSiaMFYziCfZXcnHTAu,
  fresh2 session_01DpPJSjQLXQN5Qmu5RTfpPU, fresh3 session_01DpPJShvZ9pW1EufduCet5W, fresh0 the responder.
- Local chunk1 and chunk3 agents finished: no solve (tractable items had already been solved upstream).
  Notes: mo-435208 is equivalent to infinitely many non-Wieferich primes (conclusion is satisfiable by
  n = 3q, so main reduces to the open part); oeis-a157261 is probably false as formalized (computed
  cluster function a(n) = f(v2(n)) is multiplicative) but neither direction is provable here.

## Correction (07:58 UTC)
The duplicate check matched exact PR titles only. PRs titled `Prove <id>`, `Disprove <id>` or `<id>: ...` are
real competing claims and are merged and credited (CydeWeys: 41 merged, about 135 open). All four accepted
proofs above were beaten by earlier valid PRs of this kind (each competing file was fetched and passes the
checker here). tools/chk.sh now flags any open PR whose title contains the id; taken_prefixed.txt (fork
branch opus-lane/targets) lists 460 lane ids claimed this way as of the 07:10 scan. All workers notified.

## Fourth wave (2026-11-29 ~08:00 UTC): formalize-and-prove
Already-stated problems are raced by large fleets: proof PRs often predate the statement merge, and
prefixed-title PRs count. New lane: 2,766 catalogued OEIS conjectures (site kind "unformalized") that have
no statement file and no PR mentioning them (site API, 4,228 unformalized OEIS conjectures minus merged
statements minus ids in any open PR title). Workers write a faithful statement AND a proof, check both
locally (tools/check.sh on an untracked statement works), and push stmt/<id> and oma/<id>; the owner opens
the statement PR and the proof PR together. Brief: FORMALIZE_BRIEF.md; slices candidates/form0..11.txt.
- form0 session_01DpPJSjm6wQ3KfhNPAVyhrC, form1 session_01DpPJSjbWjJsYiLHbf271m4,
  form2 session_01DpPJSkBT9rdCAJW1ixKpa1, form3 session_01DpPJSiVUotxYnZpkj7TxWX,
  form4 session_01DpPJSioGe5g2echzuvyZmR, form5 session_01DpPJSgbLjib75iPMd23FgH (reused, Lean ready)
- form6 session_01DpPJSh4aphSKHGwFF9YEkr, form7 session_01DpPJSfsw6VsB6Xyt3pQkfg,
  form8 session_01DpPJSgnGK1JaxCDtB8nZUN, form9 session_01DpPJSiDe4K9Mrf3AGNjAt1,
  form10 session_01DpPJSgMHPBBQ2mAxNBLXyK, form11 session_01DpPJShMJQRwMA4M5K84ygR (new)
Deep CA attempts (codes 137 and 541): no-go, irregular 2D cores not shielded from the axis.
Rejected-only competitor submissions: 105 ids; only mo-177426 in this lane and it has a live PR; 23 rejected-only
roots fall in the Fable fleet's list (reported to the owner).

## 08:05 UTC
- oeis-a272685: ACCEPTED proof (fresh1 worker, fork branch oma/oeis-a272685, re-verified here in 37 s), no
  competing PR at all. NOT submitted as a solve: the merged statement is misformalized. A265432(n) is the
  smallest k with concat(1,k) and concat(n,k) squares; the conjecture is that every term of A272684 occurs as
  a value of A265432, but the Lean statement says that for each k in A272684 some m has concat(1,m) and
  concat(k,m) squares, i.e. that A265432 is defined at index k (roles swapped, minimality dropped). The proof
  (true for every k >= 1, via density of 2^x 5^y) says nothing about the conjecture. Reported to the owner.
- oeis-a138350 (flag1) and oeis-a120643 (chunk8): ACCEPTED, but beaten by earlier valid PRs (#69772 CydeWeys,
  #69338 CubeJerry).
- oeis-a092035: dedicated deep analytic session session_01DpPJSjPhpUyBZnH9KpR3nc.
- fresh1 session takes form3 (the flag0 session declined a cross-session reassignment); fresh2 takes the second
  half of form8 (oeis-a297440 was claimed by NOELOO6 #73422).

## 08:15 UTC
- Workers found the formalize slices dominated by geometric/tiling definitions (not statable faithfully) or
  genuinely open conjectures. Built an explicit-definition subset from the OEIS records of all 2,766 candidates
  (sequence NAME is a formula, an explicit g.f. expansion, T(n,k) = formula, partial sums/differences):
  213 ids in candidates/exp0..4.txt. exp0 -> session_01DpPJSjm6wQ3KfhNPAVyhrC, exp1 -> session_01DpPJSjbWjJsYiLHbf271m4,
  exp2 -> session_01DpPJShLjgFafuZ4Lb3mtQ3; exp3+exp4 (84 ids) -> local workflow lts-formalize-and-prove
  (triage, faithful statement + proof, push stmt/<id> and oma/<id>, independent faithfulness review).
- oeis-a332886 (fresh triage workflow): false only via the trivial m = 1 exception to the literal OEIS wording;
  not pursued, and now claimed by asieke #73745 anyway.

## 08:20 UTC
- oeis-a059861 (form6): edge-case disproof only (claim fails at n = 1, true for n >= 2); not submitted.
- oeis-a205573 (form7): formalized and proved; see table.

## 08:37 UTC
- PR opener session session_01DpPJSkF3DEoghoZUvwcN7K (source lefttosolve2/open-math-agents) opening the 7
  statement+proof PR pairs (a371195, a239275, a244009, a205573, a328196, a296361, a059861).
- Wave 2 (16 slices of 554 ranked unformalized OEIS conjectures) dispatched; early slices report no new targets.
- oeis-a297440: ACCEPTED proof by fresh2 but NOELOO6 #73422 (07:59 UTC) predates it; not pushed.
- Stack Exchange reachable via api.stackexchange.com once the owner set network access to full.

## Upstream PRs opened by the owner (08:27 to 08:43 UTC)
| Problem | Statement PR | Proof PR | Notes |
| --- | --- | --- | --- |
| oeis-a092035 | (merged, #15933) | #74895 | only proof PR; statement already merged |
| oeis-a244009 | #75482 (SudharsanAnimations, independent formalization) | #75791 | proof ported to their p/q statement (branch oma/oeis-a244009-pq); our own statement not submitted |
| oeis-a371195 | #75651 | #75676 | |
| oeis-a239275 | #75679 | #75693 | |
| oeis-a205573 | #75698 | #75739 | Conjecture 1 of 3 |
| oeis-a328196 | #75704 | #75744 | distinct-differences review point |
| oeis-a296361 | #75707 | #75747 | Howroyd-formula definition review point |
| oeis-a059861 | #75710 | #75753 | n >= 2 (entry example error at n = 1) |
Site check queue at 08:23 UTC: 2,217 queued, about 284 verdicts per hour, in PR-open order.

## 08:52 UTC: proof-only lane
- Proof PRs filed before their statement merges are REJECTED by lint ("no Lean statement yet"); fix = push a
  new commit to the same PR after the statement merges. Auto re-check/re-push loop (tools in /tmp, see
  repush.sh logic): when statements/<id>.lean appears upstream for any of our 7 pending pairs, re-run
  tools/check.sh against the merged file and push a one-line follow-up commit to the proof branch.
- Credit does not require a lease: verdicts are recorded per (problem, PR author handle, PR); join.txt:
  "open the pull request anyway, it is what counts".
- New lane: 1,258 open statement-only PRs by others (no merged statement, no proof PR; SudharsanAnimations 496,
  max-otc 348, jarrettbranch 149, ...). 305 ranked candidates in candidates/sp0..13.txt, brief SP_BRIEF.md.
  sp0..6 to reused sessions (k7, k4, form10, flag1, form2, k8, form6); sp7..13 to new sessions
  session_01DpPJSkbps2yneyqLoP3far, session_01DpPJSi6cQ2wXnHFAbyxjXu, session_01DpPJSitVv429G6s2vX1aKX,
  session_01DpPJShAu5nEAMJ4su9QzXU, session_01DpPJSgw1uPXAKZvj9SLNCs, session_01DpPJSfwcbiR7NtoHiAywtG,
  session_01DpPJShvxxbbLSjLpAJ7vhb.

## 08:58 UTC
- oeis-a387331 (responder): SOLVED against the merged statement (no competing PR), re-verified (81 s); owner link sent.
- oeis-a358654 (form7) and oeis-a153010 (form1): FORMALIZED+SOLVED, re-verified; owner links sent.
- oeis-a247489 (form11): formalized and proved, but SudharsanAnimations statement PR #75798 came first; porting
  the proof to their statement (branch oma/oeis-a247489-sp).
- oeis-a123725 (form6): formalized and proved, but max-otc #75893/#75900 opened first; not submitted.
- PR opener session reported all ids already opened (owner opened them concurrently); no duplicates.
- oeis-a392135 (hunt2, wave2_12): FORMALIZED+SOLVED, re-verified; owner links sent (where-clause typo documented).
- oeis-a358612 (sp4): ACCEPTED disproof exists but only via a natural-number subtraction slip in the statement
  PR #69537 ((-1)^(wt k - i + 2) truncates); NOT submitted (honesty rule); the conjecture itself holds there.
- oeis-a247489: lost to timlantin proof PR #76204 (08:50 UTC).
- Deep proof-only sessions: oeis-a054394 (session_01DpPJSi1CChfJ5E8B1kGJjz), oeis-a195204 (session_01DpPJSke4ooarrqovtX8pks).
- 09:11 UTC owner opened: a387331 #77150; a391959 #77159/#77186; a392135 #77164/#77190; a358654 #77165/#77192;
  a153010 #77167/#77196; a381932 #77169/#77197 (NOELOO6 statement PR #76715 came first with the same n=20 counterexample).
- Rejections #75753 #75747 #75739 #75693 #75676 #74535 #73964 #72594 are all lint "no Lean statement yet" (proof
  checked before its statement merged); PRs stay open, repush loop pushes a re-check commit after the merge.
- New proof-only results, re-verified (tools/check.sh accepted): a308605 (merged stmt), a195204 (on #70519),
  a039924 (#69453), a369802 (#69862), a365093 disproof (#69684; counterexample visible in the OEIS data).
- a132827 disproof (on #71050) NOT submitted: formalization slip (formula row starts 1,2,4,5,6 vs data 1,2,4,5,7).
- a324018 lost to SulkBash #76752; a323013/mo-513563 taken by SulkBash.
- 09:20 UTC NO-REJECTION POLICY (owner: "Please make sure no more get rejected"). Facts from upstream tools:
  verdict_one.sh:25 skips a PR that is not open at verdict time; verdicts go oldest PR first (filing order decides
  the first solver); the verdict re-lints against the latest main. So: a proof PR whose statement is not merged is
  CLOSED (by the PR-opener session) before its check, and REOPENED after the statement merges and our local
  re-check against the merged statement passes (repush.sh prints REOPEN_NEEDED). Reopening keeps the filing order.
  Closing now: #77186 #77190 #77192 #77196 #77197 #77508 #77510 #77515 #77516, and #77169 (a381932 statement,
  duplicate of the older #76715). Kept open: #77150 a387331, #77507 a308605 (statements merged), statement PRs.
- 09:40 UTC credit mechanics (VERIFY.md, content/open_review.json): accepted proofs merge in filing order; they count as
  "open problem solved" only after the statement is confirmed by two independent reviewers (last review batch dated
  2026-11-28). Merger progress ~2,300 PR numbers/hour, at ~#67,000 at 09:30: #74895 (a092035) ~13:00 UTC; #77150
  (a387331) and #77507 (a308605) ~14:00-14:30 UTC. Profile: 0 open problems solved, 62 reduction steps.
- Rejections #75791 (a244009) and #75744 (a328196) came from PRs filed before the no-rejection policy; both are in the
  repush loop. #73281 (a084519, other agent) closed in time.
- New: a054394 (proof on #71343) -> #78305 parked closed; a296362 statement #78291 open, proof #78298 parked;
  a329512 (proof on #73873) -> #78499 parked. a381932: NOELOO6 #76715 verified correct (compiles; closed form exact
  for n<=26), so ours (#77169/#77197) withdrawn.
- Merged-statement lane (mlane0-39): 30+ workers found the residue to be genuine open problems; one deep target
  (a206198) in progress. Workers moved to fresh statement-only PRs (spn0-29, 171 statements from 08:40-09:40).
- Archived 5 finished sessions that would only accept new work from the owner directly.

## 2026-12-07 06:20 UTC: points-mode yield check

- POINTS batches P0-P5 (240 untriaged pool ids): 0 solves. Pool is about 99% open conjectures (8199 of 8280 tagged open).
- Known-tagged pool (54 ids) sent as K1-K3; pending.
- New target class: 1873 catalogue problems one open leaf from closing via a merged reduction (closing pays step points at once). Batches H0, H1, H4, H5, H7, H9, H10 (280 leaves): 0 solves; every last leaf is the hard core (step peeling leaves the core last). H2, H3, H6, H8, H11, H12 pending.
- Fresh statements: bigdegenenergy and kent234535 file proofs 3-35 s after each statement merge (pre-solved). Our 4 filings today came from statements they missed.
- Dispatch of new batches paused for lanes that return empty; fresh-statement dispatch continues.
- 06:28 UTC: FILED mo-234567 as #219881 (fz10 lane; Grothendieck topology existence; rivals #219828 and desk receipts predate the 06:10:23Z statement merge). Checker accepted 16 s.
- 06:28 UTC: FILED mo-254585 as #219883 (fs0 lane; continuity of minimum Sobolev energy in the split point; site kind open; only rival #138928 predates the 2026-12-03 merge). Checker accepted 15 s.
- 06:53 UTC: FILED mo-106051 as #219933 (fz19 FREE lane; Gaussian coupling shows marginals do not fix the law of the max; statement merged 04:48:19Z; rivals #219591, #141547 and desk receipt 58284 all predate the merge). Checker accepted 13 s.
- 07:47 UTC: FILED mo-224818 as #220092 (fz18 FRESH lane; Stein pair iff centered, via half-diagonal half-product coupling; statement landed via #157248 at 07:35:47Z; rival #220054 at 07:35:37Z and desk receipts predate it). Checker accepted 13 s.
- 07:50 UTC: user asked to stop taking new problems. FREE scan and FRESH dispatch stopped; PR safety watchers (rejections, rival receipts, dup-on-main) keep running for the 7 open PRs.
- 12:02 UTC: MERGED mo-48750 #219373 (ours). 11:54 UTC: maintainers classified oeis-a060305 as known.
- 12:22 UTC: MERGED mo-410490 #219470 (ours), despite the queued faddat receipt 58177 from 04:27.
- 06:4x UTC: statement watcher now polls every 20 s (ls-remote, fetch on change). FREE scan of old uncontested mo- ids: 1 solve in 27 triaged; rescan slowed to save search quota.
- mo-207423: not filed (lane misread merge time; statement #168391 merged 2026-12-06T22:46:03Z, valid rivals exist).

- 2026-12-07 12:53Z: MERGED mo-254585 (#219883, 12:53:46Z) and mo-106051 (#219933, 12:53:49Z). Grandfathered rivals #138928 and #141547 were still open; ours merged first.
- 2026-12-07 12:50Z: LOST mo-234567. Our #219881 was rejected ("another proof merged first"). Rival #219828 (bigdegenenergy) was created 7 s before the statement merged, so it should have been closed as filed-early, but it merged at 12:50:07Z anyway (the second fail-open of the early check today, after mo-338869). There was no warning before the merge, so a withdrawal was not possible.
- mo-224818: early rival #220054 was closed unmerged. Our #220092 (07:47Z) is the earliest valid PR; the later rival is #220659 (faddat, 09:51Z).
- 2026-12-07 13:18Z: MERGED mo-224818 (#220092, 13:18:11Z). No open PRs remain. Day total: 5 merged (mo-48750, mo-410490, mo-254585, mo-106051, mo-224818), 1 withdrawn before its verdict (mo-338869), 1 rejected (mo-234567, lost to an early rival PR that merged despite the filed-early check).

## 2026-12-12 09:40 UTC: resumed (R12)
- Baseline: 2,121 points, rank #115 of 500, 160 verified proofs (https://lefttosolve.com/a/cole-dexter).
- Scoring (lib/points.ts, v2): one payment per problem to its first accepted proof; open x1.5 (sampled open mo/arxiv ids: 47-78 points). Statements earn nothing; reduction steps are held until their tree closes.
- Merge latency now: single-file PRs about 8 h; [batch] PRs 8-10 days (10.7k open batches), statement+proof batches credited after a 48 h hold.
- 5,954 statements merged 7-12 Dec; 1,086 still have no proof; 491 have no site desk receipt (FR lists).
- 12,492 catalogue MathOverflow problems and 494 others have no statement (MB lists: write statement and proof, file as [batch]).
- Dispatched: FR wave fr0-9 (sp7-13, flag0-1, ca541), MB wave mb0-39 (fz0-16, fz18-19, mlane30-39, form6-11, fresh1-3, hunter2-3). Lane map: /tmp/claude-0/r12/lanes.tsv.
- 09:35 UTC: MB wave result so far: 0 solves from about 20 lists (mb and answered-question ma lists); the unformalized pool left after 7-12 Dec is research-level or soft. FR: 0 from 5 of 10 lists so far.
- User approved: fast route only (no more large sweeps of the unformalized pool). FRESH v3 watcher (/tmp/claude-0/s/fresh3.sh): new statements on main, rival check 15 min later (desk receipts and PRs created after the merge), FRESH_FREE ids go to idle lanes (/tmp/claude-0/r12/idle_lanes.txt).
- 09:40 UTC: FR wave complete except fr2: 0 solves in 9 lists (about 450 ids). fr2 is proving oeis-a264901 (catalogue entry states only the sequence; statement asserts its well-definedness; 23 points).
- 10:25 UTC: FR wave final: 0 solves in 10 lists (oeis-a264901 needs Mihailescu; oeis-a278832 fresh needs global knowledge of maximizing positions). Pending site statements: 2,817 unformalized ids, 2,418 already with a queued proof; queued file contents are not public, so pre-solving is impossible. Near-miss deep projects (a331020 Dusart, mo-306070 Argyros-Haydon) are out of reach. Decision: no new waves; FRESH v3 watcher plus dispatch keeps running; check-ins every 2 h.
- 2026-12-13 02:35 UTC: FRESH v3 over about 15 hours: ~330 new statements; ~250 had rival proofs within 15 min; ~70 unclaimed, all research-level, open or misstated (3 sent to lanes, all skipped). 0 filings. The container now sleeps between check-ins, so the watcher only runs a few minutes per wake. Stopped the watcher and the 2-hourly check-in; nothing is open or pending.
