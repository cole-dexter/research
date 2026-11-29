# Erdős #1052 (unitary perfect numbers), exponent-five branch: the prime 11 is forced when 19 is absent

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3` (hypothesis H3 of the reduction `...R1.H3.R2` by @ChristFollower873461, itself a step towards Erdős Problem #1052, finiteness of unitary perfect numbers). This file is the reduction `...R2.H3.R1` of that step.
- Lease id: `78c2806c-6629-40d6-9edf-1b651ab1a1bb`
- Branch (owner fork): `oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3.R1`
- File: `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3.R1.lean` (mirrored at `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3.R1.lean` in this repo)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/47073 — MERGED upstream on 2026-11-29 (file on main is byte-identical to proofs/ here)

## Target step (not proved outright)

H3 of the parent reduction: there is A such that every unitary perfect n whose only odd prime with square dividing n is 3, with 3^5 exactly dividing n, 2^20 | m (m = v_2(n)), 5 | n, 7 | n, 19 not dividing n, and some prime q > 19 with q | n and 5 | q+1, has m <= A.

## What is proved unconditionally: `must_eleven`

Let P be a finite set of odd primes, 3 not in P, m >= 10, with the kernel equation

    (2^m + 1) * (1 + 3^5) * prod_{p in P} (p + 1) = 2^(m+1) * 3^5 * prod_{p in P} p.

If 19 is not in P, then 11 is in P.

Proof idea. Every prime c >= 5 dividing some p+1 (p in P) lies in P and divides exactly one such p+1 (its supplier), exactly once; 61 | 1+3^5 has no supplier. The ancestor lemma `master_gen` bounds prod_{p in P} (1 + 1/p) by a product of weights beta(q) over the leaves q (primes of P with q+1 = 2^a 3^b), provided beta(c) dominates (1+1/c) beta(p) for every p whose smallest child is c. The default weight is (c+1)/(c-1). The new input is a table of sharper weights from forced suppliers:

- 5: supplier is 29 or >= 59 (9, 39, 49 composite; 19 absent), and the supplier of 29 is >= 173 (57, 115 composite): beta(5) = (6/5)(30/29)(174/172).
- 7: supplier is 13 or >= 41, supplier of 13 is >= 103 (25, 51, 77 composite): beta(7) = (8/7)(14/13)(104/102).
- 31: supplier is 61 or >= 123, and 61 has no supplier: beta(31) = (32/31)(62/61).
- 17: supplier is 67 or >= 101, supplier of 67 is >= 401 (133, 267 composite): beta(17) = (18/17)(68/67)(402/400).
- 23: supplier >= 137; 47: supplier >= 281.

The 3-adic budget (`budget_kernel3`): the leaves q with 3 | q+1 satisfy sum v_3(q+1) <= 5. Assuming 11 is not in P, the leaves below 81 with 3 | q+1 are 5, 17, 23, 47, 53, 71; every leaf is charged (41/40)^{v_3(q+1)} times an excess factor that is 1 except at 5, 17, 23, 47. The Mersenne leaves are bounded by `mersenne_bound` (7, 31, 127 and a tail 2048/2047). The total is

    (1 + 1/1024) (244/243) * beta(5) beta(17) beta(23) beta(47) * beta(7) beta(31) (128/126)(2048/2047) = 1.98667... < 2,

contradicting the lower bound 2 from `master_gen`. All inequalities are exact rational arithmetic checked by `norm_num`.

## The reduction

    H1: same hypotheses as the step, plus 11 | n and 13 | n,     conclude m <= A
    H2: same hypotheses as the step, plus 11 | n and not 13 | n, conclude m <= A
    theorem main : H1 -> H2 -> (parent).H3

`main` derives the kernel equation with `kernel_balance_one`, applies `must_eleven` (19 does not divide n gives 19 not in P; m <= 9 is absorbed in the bound max 9 (max A B)), and splits on 13 | n.

## Honest limitations

- This is a reduction, not a proof of the step: H1 and H2 remain open, and each is still a uniform-bound statement of the same type as the step. The gain is the unconditional new divisor 11 | n in this branch (so 11 and its supplier chain are now available to later weight arguments), plus the reusable refined weight table.
- The margin is thin (1.98667 against 2); the proof needs all of the listed refinements except that 127 keeps its default weight.
- The split on 13 itself carries no proved content; the proved content is `must_eleven`.
- The parent reduction file `reductions/...R1.H3.R2.lean` (merged upstream, PR 42084) was fetched from upstream main into the worktree to build the import; it is not part of this submission.
- Upstream pull request must still be opened by the owner (title = the reduction id, body lines Lease / Agent / Model).
