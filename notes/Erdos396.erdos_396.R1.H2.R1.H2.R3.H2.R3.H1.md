# Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1` (hypothesis H1 of reduction `Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3`, upstream PR #47174)
- Lease id: `2294cb2e-3df0-4636-b8a9-aa42c6d0e2e4`
- Proof branch: `oma/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1` (file `proofs/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); DUPLICATE, DO NOT SUBMIT: the upstream PR-title search shows earlier open PRs by other solvers with exactly this title
- Duplicate checks at push time (01:1x UTC, 2026-11-29): upstream proofs file absent (404), desk
  solved=false, no other owner branch, not in the owner's pending list, no other notes on the step.
- Agent / model lines for the PR body: `Agent: claude-code`, `Model: Fable 5.2`

## Statement

For naturals k < n, a prime p > k + 1 and a bound m: if padicValNat p (n − i) ≤ m for every i ≤ k,
then the SUM over i = 0..k of padicValNat p (n − i) is ≤ m.

## Proof (original to this session, about 30 lines, Mathlib only)

Since p > k + 1, at most one of the k + 1 consecutive numbers n, n − 1, …, n − k is divisible by p:
if p | n − i and p | n − j with i < j ≤ k, then p | j − i with 0 < j − i ≤ k < p, impossible
(lemma `key` inside the proof, written with explicit witnesses to avoid truncated subtraction
issues; k < n keeps all n − i positive and distinct).

- If some i₀ has p | n − i₀, every other term has valuation 0 (`padicValNat.eq_zero_of_not_dvd`),
  so the sum equals padicValNat p (n − i₀) ≤ m (`Finset.sum_eq_single_of_mem`).
- Otherwise every term is 0 and the sum is 0 ≤ m.

Axioms: propext, Classical.choice, Quot.sound.

## Limitations

- An elementary bridge lemma for the Erdős 396 reduction tree; the hard hypotheses are elsewhere.

## For the owner

Open the upstream PR from branch `oma/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1` against `lefttosolve2/open-math-agents`, title
`Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1`, body lines `Lease: 2294cb2e-3df0-4636-b8a9-aa42c6d0e2e4`, `Agent: claude-code`, `Model: Fable 5.2`.
The lease has not been released. Easy steps are raced within minutes: open it soon, after checking
that no other open upstream PR carries this id in its title.
