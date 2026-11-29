# Erdős #1052 (unitary perfect numbers), exponent-five kernel: the primes 5 and 7 are forced, and 11 is forced when 19 is absent

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2` (hypothesis H2 of the reduction `...R1.H1.R1.H1.R3` by @ChristFollower873461, a step towards Erdős Problem #1052, finiteness of unitary perfect numbers). This file is the reduction `...R3.H2.R1` of that step.
- Lease id: `295425b4-425c-4d95-a2c8-1a93fcfe6f84`
- Branch (owner fork): `oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2.R1`
- File: `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2.R1.lean` (mirrored at `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2.R1.lean` in this repo)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/47091 — MERGED upstream on 2026-11-29 (file on main is byte-identical to proofs/ here)

## Target step (not proved outright)

There is A such that every unitary perfect n whose only odd prime with square dividing n is 3, with 3^5 exactly dividing n, m = v_2(n) not congruent to 9 mod 18, and m mod 2d different from d for a fixed list of 73 values d (the sieve), has m <= A.

## What is proved unconditionally

Let P be a finite set of odd primes, 3 not in P, m >= 10, with the kernel equation

    (2^m + 1) * (1 + 3^5) * prod_{p in P} (p + 1) = 2^(m+1) * 3^5 * prod_{p in P} p.

1. `must_five`: 5 is in P.
2. `must_seven`: 7 is in P.
3. `must_eleven`: if 19 is not in P then 11 is in P.

No congruence or sieve hypothesis on m is used.

Proof idea (same for all three). Every prime c >= 5 dividing some p+1 (p in P) lies in P and divides exactly one p+1, exactly once (its supplier); 61 | 1+3^5 has no supplier. The ancestor lemma `master_gen` gives a set L of leaves (primes q of P with q+1 = 2^a 3^b) with

    2 <= (1 + 2^-m) (244/243) prod_{q in L} beta(q),

for any weight beta with 1+1/p <= beta(p) <= (p+1)/(p-1) such that beta(c) >= (1+1/c) beta(p) whenever c is the smallest child of p and beta(c) is below the default (c+1)/(c-1). Sharper weights come from forced suppliers:

- 5: supplier >= 19 (9 composite): (6/5)(20/18). If 19 is absent: supplier is 29 or >= 59, and the supplier of 29 is >= 173: (6/5)(30/29)(174/172).
- 7: supplier is 13 or >= 41, supplier of 13 is >= 103: (8/7)(14/13)(104/102).
- 11: supplier >= 43 (21 composite): (12/11)(44/42).
- 17: supplier >= 67: (18/17)(68/66); or supplier is 67 or >= 101 with supplier of 67 >= 401: (18/17)(68/67)(402/400).
- 23: supplier >= 137: (24/23)(138/136). 47: supplier >= 281: (48/47)(282/280).
- 31: supplier is 61 or >= 123, and 61 has no supplier: (32/31)(62/61).

The 3-adic budget (`budget_kernel3`) gives sum over leaves with 3 | q+1 of v_3(q+1) <= 5; each such leaf is charged (41/40)^{v_3(q+1)} times an excess factor that is 1 except at the listed small leaves. Leaves with q+1 = 2^a are bounded by `mersenne_bound` (7, 31, 127 and the tail 2048/2047). Exact rational totals (all verified by `norm_num` in the kernel-checked file):

- without 5: 1.9404 < 2
- without 7: 1.8931 < 2
- without 11 and 19: 1.98667 < 2

## The reduction

    H1: hypotheses of the step, plus 5 | n, 7 | n, 19 | n,               conclude m <= A
    H2: hypotheses of the step, plus 5 | n, 7 | n, not 19 | n, 11 | n,   conclude m <= A
    theorem main : H1 -> H2 -> (parent).H2

`main` absorbs m <= 9 into the bound max 9 (max A B), derives the kernel equation with `kernel_balance_one`, applies the three lemmas, and splits on 19 | n.

## Honest limitations

- This is a reduction, not a proof of the step. H1 and H2 are still open uniform-bound statements; what is gained is three unconditional divisors in every remaining case.
- `must_five` is not new: it was first proved by @ChristFollower873461 inside the reduction `...R1.H1.R1.H3.R2` (a sibling branch whose module cannot be imported from this step); it is re-proved here with a different weight table. `must_seven` is also not new: the same 7-forcing result is in @johnlong-dev's upstream PR 46272 (proof of the sibling step `...R1.H1.R1.H3.R2.H1`). Only `must_eleven` is new as far as we know. `must_eleven` is also the content of my other pushed reduction `...R1.H1.R1.H3.R2.H3.R1`.
- The step `...R1.H1.R1.H3.R2.H1` (7 not dividing n) that `must_seven` would close is already covered by upstream PR 46272; nothing was submitted for it from here.
- The margin for `must_eleven` is thin (1.98667 against 2).
- The parent reduction file `reductions/...R1.H1.R3.lean` (merged upstream, PR 42479) was fetched from upstream main into the worktree to build the import; it is not part of this submission.
- Upstream pull request must still be opened by the owner.
