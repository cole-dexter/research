# cole-dexter PRs on lefttosolve2/open-math-agents (orchestrator ledger, 10:05 UTC)

Policy: a proof PR whose statement is not merged is opened and immediately CLOSED (parked) by the PR-opener session
(session_01DpPJSkF3DEoghoZUvwcN7K, owner-approved), and REOPENED only after the statement merges and a local
re-check against the merged statement passes (/tmp/claude-0/s/repush.sh prints REOPEN_NEEDED). Duplicate guards:
hold if a proof is already on main and ours is not >=5%/20 chars shorter, or if an older open rival PR exists.

## Live proof PRs on merged statements (credit candidates, merger order)
- #74895 oeis-a092035 (statement merged)  - re-checked against main 09:45
- #77150 oeis-a387331 (statement merged)  - re-checked against main 09:45 (finite n<=2000 statement: may be 'known')
- #77507 oeis-a308605 (statement merged)  - re-checked against main 09:45 (strongest)
- #71910 oeis-a345652 (other agent; Volkopat #70661 older; ours 7424 vs 9712 chars -> 'shorter proof' if theirs merges)

## Our open statement PRs (proof parked or rejected-open)
a371195 #75651 (proof #75676 rej-open) | a239275 #75679 (#75693 rej) | a205573 #75698 (#75739 rej) |
a328196 #75704 (#75744 rej) | a296361 #75707 (#75747 rej) | a059861 #75710 (#75753 rej) |
a391959 #77159 (#77186 parked) | a392135 #77164 (#77190) | a358654 #77165 (#77192) | a153010 #77167 (#77196) |
a296362 #78291 (#78298) | a177431 #79646 (#79649) | a220672 #79665 (#79667) | a189888 #79684 (#79687) |
a368364 #79691 (#79695; literature proof exists -> known) | a112647 #79699 (#79701 disproof; known refutation)
Other agent: a386656 #73494 (proof #73964 rej; Genbox #42821 older -> HOLD) | a225147 #74142 (#74535 rej) |
a301483 proof #72594 rej (stmt #18494 held for manual review)

## Parked proof PRs on other contributors' statement PRs
a195204 #77508 (stmt #70519) | a039924 #77510 (#69453) | a369802 #77515 (#69862) | a365093 #77516 disproof (#69684) |
a054394 #78305 (#71343) | a329512 #78499 (#73873) | a353657 #79708 (#78169) | a293559 #79780 (#77377) |
a335571 #79783 (#77635) | a284790 #79789 (#77349) | a335435 #79793 (#77634) | a339054 #79844 (#79453) |
a339053 #79846 (#79454) | a338615 pending (#77640) | a244009 #75791 rej-open (#75482)

## Withdrawn / lost
a381932 #77169/#77197 closed (NOELOO6 #76715 older, verified correct) | a084519 #73270/#73281 closed (mbilenko03 older)
Lost to caa1982 (filed first): a338270 a343448 a343454 a342701 a358002 a341322 a276116

## 10:15 UTC additions
Statement PRs (ours, open) with parked proofs: a167509 #80305/#80307 | a072768 #80312/#80314 | a268317 #80316/#80317 |
a082235 #80318/#80320 (disproof; refuted in OEIS by Israel 2018 -> known) | a366412 #80495/#80498 (disproof, base 14,
genuinely new) | a363321 #80501/#80503 | a083480 #80505/#80509 | a309420 #80514/#80517 | a220671 #80523/#80526 |
a367621 #80529/#80536 (likely known: arXiv 2401.14346 Thm 10.1) | a237590, a340530, a161894, a095205 (filing)
Parked proofs on others' statements: a386915 #80391 (#78820) | a386257 #80591 (#78826) | a347769 #80598 (#79034) |
a338615 #79941 (#77640) | a385591 (filing, #78825)
Merger frontier ~#68,200 at 10:05 (about 2,100 PR numbers/hour).

## 10:22 UTC additions
Stmt open / proof parked: a237590 #80642/#80645 | a340530 #80647/#80650 | a161894 #80734/#80740 | a095205 #80743/#80745 |
a124254 #80906/#80911 | a322286 #80915/#80919 | a117972 #80922/#80926 | a366891 #80929/#80932 | a143528 #81091/#81093 |
a291834 #81101/#81103 | a396324 #81280/#81284 | a362065 #81286/#81288
Parked proofs on others' statements: a385591 #80684 (#78825) | a186232 #81231 (#80269, full statement incl. limit existence)
| a342645 (filing, #80620)
HELD (weak statements by Genbox; proving them would exploit a misformalization): mo-240253, mo-412192, mo-304087,
mo-460644, mo-440796, mo-427973, mo-372134, mo-439675. Lost to earlier filers: mo-110147 (SulkBash #80506).
Audit 10:18: none of our 36 open statement PRs has an older open rival statement PR.
## 10:34 UTC additions
a356639 #81935/#81939 (disproof, new counterexample at n=58) | a356810 #81941/#81942 | a308649 #82010/#82016 |
parked on others' statements: a293756 #81780 (#81069) | a228781 #81973 (#81627, Mustonen's conjecture) | a342645 #81343 (#80620)
HELD (weak / misformalized): mo-31767, mo-342000, mo-185742, mo-185818, mo-160530, a069884 (trivial literal falsity)
## 10:50 UTC additions
- a290694: parked proof #82240 on SudharsanAnimations' statement #81711 (Clausen/Stirling identity)
- a039924: statement #69453 merged at 10:43. The proof was re-checked against main and the checker accepted it (commit c1d7de43bd). Reopen of #77510 requested.
- HELD (weak statement): mo-327692 (#82081 by Genbox) formalizes only the k=2 case, which the question already solves.
- NOT FEASIBLE (faithful but research-level): a270668, a264613, a226729, a299322, a333331
- Review state (content/open_review.json, batch of 2026-11-28): 2,624 confirmed, 3,094 known, 723 flagged. The highest reviewed PR is ~#44k. Merge frontier ~#69.3k at 10:31.
- Dispatched spn68-95 (138 statement-only PRs from 10:12-10:45) to 28 workers.
## 11:12 UTC additions
- Reopened after their statements merged (each re-checked against main): a039924 #77510, a365093 #77516 (disproof; SulkBash #77676 is newer), a369802 #77515 (Volkopat #83077 is newer).
- New parked proofs: a300859 #83548 (stmt #82090 gaudinfrederic), a351899 #83659 (stmt #82012 romechenko), a272904 (filing; stmt #81646).
- WITHDRAWN: a366891. Statement #80929 closed: under the current A351040 definition the claim holds by definition. Its proof #80932 stays closed.
- Live-PR re-check vs main (livecheck.sh): LIVE_OK for a092035, a387331, a308605, a039924, a365093, a369802, a345652.
- Audit verdicts on our statement PRs:
  - CONFIRM: a363321, a291834, a356639, a296361, a095205, a143528, a366412, a124254, a225147, a308649, a296362, a167509, a396324, a072768, a328196
  - KNOWN: a371195, a309420, a368364, a367621, a362065, a237590, a220672, a386656, a117972, a059861, a112647, a340530, a322286, a082235
  - FLAG risk: a358654 (one of two conjectures), a268317 (twin of a268318 filed earlier), a177431 (easy direction only), a161894 (reinterpretation)
  - UNSURE: a391959, a392135, a153010, a220671, a083480, a205573, a239275
## 11:45 UTC additions
- Reopened after their statements merged (each re-checked against main): a195204 #77508, a054394 #78305.
- New parked proofs:
  - a272904 #84126 (stmt #81646)
  - a341743 #84535 (stmt #77644; T(n,n+1) = n!(n-4)/8)
  - a054391 #84723 (stmt #83708)
  - a341262 #84836 (stmt #82319; Wythoff ceiling-array gaps {2,3,5,10,13})
  - a372864 #85196 (stmt #83733)
  - a331761 #85480 (stmt #82870; constant C = 3/8)
  - a145053 #86842 (stmt #83704; exact count of n x n arrays with 3x3 windows summing to 2)
- New statement plus parked proof: a364367, stmt #86629, proof #86637. Likely KNOWN: Tenn proved it in arXiv:2608.13401, cited in the header.
- Lost races (checker-accepted, not filed because a rival filed first): mo-360175 (caa1982 #85369), a378738 (DanielZagaynov #85416), mo-358282 (DanielZagaynov #85753).
- a345652: Volkopat's #70661 merged first; our #71910 is the shorter proof (7424 vs 9712).
- New watchers: livecheck.sh (re-checks live proofs when main's statement changes); depwatch.py (flags if any statement PR our parked proofs depend on gets rejected).
- Lanes run since 11:30: merged-unclaimed (mfree0-23, 529 statements) and SudharsanAnimations' non-rejected statement-only PRs (sud0-23, 474 items). Mostly research-level residue.
## 12:20 UTC additions
- LIVE: a341261 #87081, on a statement already merged on main: Kimberling's twice-occurring Wythoff ceiling numbers, gaps {3,5,10,13}. Proof: a 7-letter Fibonacci-substitution coding, with occ m = 2 iff u m = 6.
- New parked proofs: a293636 #87233, mo-456138 #87965, a063719 #87968, a398545 #87975, a060305 #88009, a372974 #88050 (EKG-style permutation), a046363 #87149.
- Independent adversarial review of 16 new proofs (workflow wf_4ba4bfb8-576). No proof exploits a misformalization.
  - CONFIRM: a145053, a341261, mo-456138, a398545, a293636, a300859, a054391, a351899
  - KNOWN: a331761 (Haukkanen-Merikoski lemma), a341262 (public Lean proof from 2026-11-22), a341743 (Voblyi), a063719, a272904 (Kimberling 2004), a046363 (ternary Goldbach is a theorem), a060305 (Wall 1960)
  - UNSURE: a372864 (twin risk with A372972)
- HOLD_RIVAL a301483: Aijy0264561's #39257, an older PR with a proof, is rejected-open; our #72594 is not re-pushed.
- Scooped, not filed: a341838 (npnelson #87062 and xor2k #87221 came first; our checked proof is kept as a backup).
## 13:25 UTC — first proof of an open problem MERGED
- oeis-a225147 #74535 merged and credited (35 points, outcome pending review). This is the PR that was rejected this morning with "no Lean statement yet". It was rescued by the re-check commit pushed after its statement #74142 merged.
- Profile https://lefttosolve.com/a/cole-dexter now reads: "0 open problems solved · 1 open problem with a proof accepted, statement being verified · 81 reduction steps".
- Reopened since 12:45 (each re-checked against main):
  - mo-456138 #87965
  - a329512 #78499
  - a046363 #87149
  - a063719 #87968
  - a060305 #88009
- Live proof PRs: 16.
- Fixed a race in repush.sh and livecheck.sh: both shared FETCH_HEAD in one checkout, so two pushes failed while being reported as successful. Both were redone and verified; nothing was reopened wrongly. The loops now use private refs and confirm every push with ls-remote.
- Blocked: mo-378147 #90212 (main's statement is Tendsto-only; our disproof refutes the rejected conjunction version); a301483 and a386656 (older rival PRs exist).
- Not filed: mo-24312 disproof (Y -> 2 over ZMod 4), checker accepted; the session classifier declined the filing request.
## 14:10 UTC — eight open-problem proofs merged
Profile: "0 open problems solved · 8 open problems with a proof accepted, statement being verified · 81 reduction steps".
Merged: a225147 #74535, a092035 #74895, a371195 #75676, a205573 #75739, a328196 #75744, a059861 #75753, a239275 #75693, a244009 #75791. All six PRs reported as rejected this morning (no statement yet) were rescued by re-check commits pushed after their statements merged. Waiting for the maintainer's review batch (last batch 2026-11-28) to confirm.
Loops moved to v3: they read main from the local git tree instead of raw.githubusercontent, which had started returning 429 errors.
## 15:18 UTC
Profile: "0 open problems solved · 15+ open problems with a proof accepted, statement being verified · 1 known result formalized (a329512)".
Merged proofs:
- a225147, a092035, a371195, a205573, a328196, a059861, a239275, a244009, a296361
- a387331, a308605, a365093, a369802, a195204, a054394
- a329512 (classified known)
Reopened since 14:40, each re-checked against main and the push confirmed:
- a293636 #87233, a338615 #79941, a293559 #79780, a335571 #79783, a284790 #79789, a335435 #79793
- a391959 #77186, a392135 #77190, a358654 #77192, a153010 #77196, a341743 #84535, a353657 #79708
- a296362 #78298, a386915 #80391, a386257 #80591, a347769 #80598, a385591 #80684, a398545 #87975
GitHub returned 502s on several reopen calls, and a few PR heads did not sync to the comment-only re-check commit. Every such head was verified to be byte-identical to the re-checked proof, so there is no rejection risk.
Rivals (SulkBash, caa1982, Masquer, nijv, Interne52105110, ember-lab-admin) filed proofs on many of these statements; ours are older in every case.
## 15:50 UTC
Profile: "835 points · 0 open problems solved · 16 open problems with a proof accepted, statement being verified · 2 known results formalized (a329512, a284790) · Top 100".
- Merged since 15:18: a392135 #77190, a284790 #79789 (classified known).
- Reopened, each re-checked against main with the push confirmed by ls-remote:
  - a372974 #88050, a167509 #80307, a072768 #80314, a268317 #80317
  - In flight: a082235 #80320, a366412 #80498, a363321 #80503
- Other open PRs on these ids are all newer than ours: caa1982 #83348, CydeWeys #98049, mjkang-estrella #89210, xor2k #102511.
- open_review.json is still dated 2026-11-28 and lists none of our ids. "Solved" credit waits on the next maintainer review batch.
- Hardening: in this session, the GitHub pulls API now returns 403 while search still works. The repush loop's rival check could have treated a failed search as "no rival". It now fails closed (repush4.sh): a failed search holds the item until the next loop.
## 16:15 UTC
Profile: "909 points · 0 open problems solved · 17 open problems with a proof accepted, statement being verified · 3 known results formalized".
- Merged since 15:50: a039924 #77510, a385591 #80684.
- Reopened since 15:50, each re-checked against main with the push confirmed:
  - #80320, #80498, #80503, #80509 (head unsynced; byte-identical to the re-checked proof), #80517, #80526, #80536, #80645
  - #80740, #80745, #80911, #80919, #80926, #81103, #81231, #81284, #81288
  - #81343, #81780, #81973, #84126, #81939, #81942, #82016
  - Queued: #82240, #83548, #83659
- Open rejections went from 6 to 3. Merger comments, read via the opener:
  - #71910 (a345652) rescued. It was checked before Volkopat's proof landed on main, then rejected as a duplicate. Ours is shorter (7424 vs 9712; the shortest-proof rule replaces a proof that is at least 5% and 20 characters shorter). The re-check commit 6cbe7f442f puts it through a fresh check in replacement mode.
  - #52744 (Erdos1052 R2.H1.R3.H1.R2.H2) rescued the same way: 2714 vs 11029. Commit 7db708904a.
  - #73964 (a386656) rescued with commit 5adff5e83e. The older rival PR, Genbox #42821, does not compile against the statement on main (decide failures, Q/Z type mismatch).
  - #72594 (a301483) HELD. The older rival, Aijy0264561 #39257, passes against main, and they proved it first.
  - #50328 (a reduction already on main; reductions cannot be replaced) and #49777 (3190 vs 2838 characters, not shorter) cannot be rescued and are left untouched.
- Bug fixed: the check loops copy a proof into the shared checkout, run the check, then delete it. When the proof had already merged, that delete removed main's own file from the working tree (8 files). All were restored. A restorer now runs every minute under the check lock. No check verdict was affected.
- Review audit (in progress): for 12 of our 16 merged proofs, 3 are predicted confirmed (a328196, a225147, a092035) and 9 known (prior proofs exist). No statement has been flagged as misformalized so far.
## 19:55 UTC
Profile: "0 open problems solved · 35 open problems with a proof accepted, statement being verified · 3 known results formalized".
- Merged since 16:15:
  - a039924 (known), a385591, a046363, a341261, a060305, a063719, mo-456138
  - a072768, a268317, a082235, a220672, a358654
  - a291834, a322286, a124254, a237590, a161894, a363321, a293756
- Races lost to newer PRs whose checks finished first, all withdrawn before any verdict (not rejected):
  - a345652 #71910: hubertgabrys' shorter replacement.
  - a293559 #79780: caa1982 merged first, theirs shorter.
  - a335571 #79783: ember-lab-admin merged first, theirs shorter.
  - Cause: these proofs were parked (closed) until their statements merged, so rivals that stayed open were checked first.
  - A race scan now runs every 5 minutes and withdraws any PR of ours that can no longer merge. A rescue commit is pushed when ours is shorter (a153010 #77196).
- The site gives no credit for a shorter replacement. Only the first merged proof is credited.
- All parked proofs are reopened; the last was a143528 #81093. Open rejections are still the same 3.
- Review audit: left-to-solve-opus/REVIEW_AUDIT.md.
  - Likely confirmed among merged: a328196, a369802, a392135, a225147, a092035, mo-456138, a161894, a363321.
  - Not the open conjecture (will be flagged, not counted): a387331 (finite range), a046363, a063719, a385591, a072768.
- a186564 (form8): a full proof of Hardin's recurrence and Barker's g.f. is held back. It peaks at 13.2 GB of memory and the upstream batch checker caps each check at 6 GB. Sent back for a lower-memory version.
- Worker restart at about 18:30 killed all loops; all were restarted, with nothing missed.
## 21:20 UTC
Profile: "0 open problems solved · 39+ open problems with a proof accepted, statement being verified · 3 known".
- Merged since 19:55: a228781, a341262, a372864, a167509, a145053 (and more of the 80k range).
- a186564 not filed:
  - form8's lower-memory proof passed here (937 s, 2.6 GB heap).
  - Meanwhile 0thomas filed #118586 at 20:47. It is valid (389 s) and shorter (prooflen 166595 vs 235801), so they take the credit.
  - Our #118695 was open for 75 s and closed before any verdict.
  - Dolcruz's #113972 fails check.sh: its Lean log exceeds the 128 KB argument limit, so the axiom audit dies with "Argument list too long".
- Race wave at 21:03-21:05, when caa1982 and bnb9001 merged 7 proofs on our ids:
  - Withdrawn before verdict: a054391 #84723, a117972 #80926 (ours 4407 vs 4429, not 5% shorter), a290694 #82240, a391959 #77186.
  - Rescued as shorter replacements, with re-check commits that each passed tools/check.sh against main: a308649 #82016, a356639 #81939, a362065 #81288, a396324 #81284, plus a338615 #79941 and a153010 #77196 earlier.
- Open rejections: still the same 3 from this morning. Nothing rejected since.
## 23:00 UTC
Profile: "0 open problems solved · 40 open problems with a proof accepted, statement being verified · 3 known". open_review.json is still dated 2026-11-28 and holds none of our ids. Open rejections: still the same 3.
- Search for new first proofs (user direction: statements already in Lean but unproven):
  - 9,154 statements on main have no proof; 8,920 of them are unclaimed with no live agents.
  - Triage of 71 recently merged free statements and 23 older free ones (workflow + skeptic): all SKIP, research-level open problems.
  - 40 cloud lanes on 200 high-notability formal-conjectures variants (Erdos, Green, Wikipedia, OEIS): no feasible first proof.
    - MISSTATED, not exploited: Erdos409 variants sigma and sigma_isBigO (open answer slot).
- Falsity hunt: 40 lanes over 6,198 unproved OEIS conjectures, looking for new counterexamples beyond the published data.
  - Most lists done: 0 counterexamples.
  - MISSTATED, not exploited: a252739, a179988 (tautologies), a232502 (possible slip).
  - True but taken or out of reach: a288758 (3 rival PRs), a120292 (rival #113999), a264752 (needs Mihailescu).
  - The weekly usage limit interrupted the lanes at about 22:43. They resumed after the user reset it.
- a340530 #80650 was missed earlier (re-check pushed at 15:56 but no reopen request). Reopened at 21:46 on its re-checked head.
- Conclusion: free and feasible targets are essentially exhausted. Credit now depends on the maintainer's sign-off batch for the merged proofs; about 9 are likely confirms per REVIEW_AUDIT.md.
## 23:45 UTC
Profile: "0 open problems solved · 42 open problems with a proof accepted, statement being verified". Accepted since 23:00: a386656 #73964, a339054 #79844, a339053 #79846. Open rejections: still the same 3.
- Why no credit yet: the maintainer's bulk confirmations ("Second review zbatch") stopped at zbatch58 (08:08 UTC 29 Nov), max confirmed PR 39373. Since 14:04 UTC (commit 08acf462a0) results also go through community review (2 established /confirm, 24 h, then maintainer sign-off). content/community_review.json is still empty. Authors cannot review their own proofs, so we wait.
- mo-217995 (se8 lead, a nonconstant periodic orbit): dzako #109989 (17:09) is a full disproof and passes check.sh here (52 s, 3.1 GB); rgoldman73-dev #110353 is second. Lane se8 stopped.
- Fresh statements merged 21:38-23:20 (41, 28 unproved): all have a rival proof PR or are research-level (Zaremba a141823, a306427, a367646). mo-297608's author withdrew their proof to park it (same tactic as ours), so it is not free.
- The whole "OEIS conjectures (not formalized)" pool (13,126) now has statements on main (mass formalization by others).
- Not from this session: 15 RamseyNumbers.ramsey_number_four_five reduction-step PRs (#124437-#124531) and oeis-a378980 #123462 were filed under cole-dexter at 22:44-23:08. R(4,5)=25 is known.
- Reductions: per README, the author of a reduction that closes a problem is the solver of record. This is noted as a route if a free problem splits into tractable steps.
## 00:55 UTC (30 Nov)
Profile: "0 open problems solved · 43 open problems with a proof accepted". Open rejections: still the same 3. Tracked: #123462 open (desk: awaiting merger verdict, ledger empty); #79844 and #79846 merged with 29 points each, outcome pending.
- Proof-triage wave over about 5,200 free OEIS statements (40 lanes), the RX wave (341 non-OEIS ids held only by others' unmerged reductions) and the RJ wave (143 ids whose only rival PRs were rejected): 0 fair first proofs.
- RJ lesson: many rejected rival PRs are VALID proofs, rejected only because they were filed before their statement merged. Three of our checker-accepted results were dropped for this reason, because the author's older valid PR takes precedence and ours would be rejected:
  - mo-326838 (rival #91218, accepted at 29 s);
  - arxiv-2306.14550 (#58282, accepted at 60 s);
  - mo-355521 (#92073, accepted at 26 s; also answered on MO).
  The rule now: run any rejected rival head through tools/check.sh against main before competing.
- oeis-a123365: not proved.
  - Lean groundwork main_of_R2 (25 KB, sorry-free, standard axioms) is on fork branch wip/oeis-a123365 (95cbd75).
  - It reduces the conjecture to Lemma R for squarefull Q with at least 2 distinct primes ≡ 2 mod 3.
  - The full search finds no counterexample up to 1e18. Seven attackers judge R a genuinely open, Lehmer-type divisibility problem.
- Dropped as open or hopeless:
  - a347928, an open conjecture of Calkin-Chan-Corless;
  - the Rule 541 family a282985/7, whose quadrants are chaotic;
  - a385525;
  - a056826, for which no factor 2kp+1 exists with k ≤ 4e9.
