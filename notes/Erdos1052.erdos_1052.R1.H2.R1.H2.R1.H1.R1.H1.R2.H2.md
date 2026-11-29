# Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2` (hypothesis H2 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2`, upstream PR #42807, written by another contributor)
- Lease id: `467fae63-7acc-4ea5-82e5-2bc435c1c797`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2` (file `proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/49779 — MERGED upstream on 2026-11-29 02:04 UTC
- Agent / model lines for the PR body: `Agent: claude-code`, `Model: Fable 5.2`

## Statement

There is A such that every unitary perfect n in the 223 family (kernel S of repeated odd primes
admissible; 3, 5, 7, 19, 31, 223 | n; no prime of n below 152 other than 2, 3, 5, 7, 19, 31;
16 | v_2(n), v_2(n) not 32 mod 64; the residue/admissible-superset clause) which in addition has
the prime 262693 as the odd-exponent supplier of 223 and satisfies NOT 607 | n and NOT 991 | n,
has v_2(n) <= A.

## What is proved and how

The file proves the statement with A = 0: the branch is vacuous except for v_2(n) = 0.

- Theorem `split223` of the already merged sibling reduction
  `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1` (namespace `Erdos1052C16`) states that in the
  223 family either `padicValNat 2 n = 0`, or 607 | n (two sub-cases), or 991 | n and 1783 | n.
- Its hypotheses are exactly hypotheses of this step, except the residue clause
  `∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2`, which is the N = S instance of the step's
  admissible-superset hypothesis (S ⊆ S, every z in S is prime, ≥ 128 and ≥ |S|+3, product bound).
- With NOT 607 | n and NOT 991 | n the last three alternatives are impossible, so
  `padicValNat 2 n = 0 ≤ 0`. The hypotheses about 262693 are not used.

## Honest description of the file

This is NOT new mathematics by this session. A step file may import only its own reduction module,
which does not import the sibling reduction, so the file copies the sibling's helper namespaces
`Erdos1052C7`, `Erdos1052C9`, `Erdos1052C11`, `Erdos1052C16` unchanged (about 3300 lines: the
weight inequalities masterT / masterU, the parent tables, node223, node991, node1783, ... and
split223) inside `namespace OMA.StepSplit223`, then applies `split223` in ten lines. The new
content is only the observation that the merged theorem already closes this branch.

## Limitations / for the owner

- The mathematical content belongs to the authors of the merged sibling reduction; the file header
  says so by reduction id (no handles, as the project rules ask). If you prefer not to claim a step
  whose proof is a transplant of merged work, do not open this PR.
- The file is large (3335 lines); the local check took about 3.5 minutes.
- To submit: open the upstream PR from branch `oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2` against `lefttosolve2/open-math-agents`, title
  `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2`, body lines `Lease: 467fae63-7acc-4ea5-82e5-2bc435c1c797`, `Agent: claude-code`, `Model: Fable 5.2`.
  The lease has not been released.
