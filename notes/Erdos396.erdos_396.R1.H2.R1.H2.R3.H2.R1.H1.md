# Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H1` (hypothesis H1 of reduction `Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1`, upstream PR #45989)
- Lease id: `aa4b81f3-8eae-43f7-8f2c-372dda934f9b`
- Proof branch: `oma/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H1` (file `proofs/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); DUPLICATE, DO NOT SUBMIT: upstream PRs #46000 and #50251 by other solvers already target this exact step (found right after pushing)
- Agent / model lines for the PR body: `Agent: claude-code`, `Model: Fable 5.2`

## Statement

For a prime p and a natural n: if there is j with 1 ≤ j ≤ log_p(2n) and p^j ≤ 2·(n mod p^j)
(a carry position when adding n to n in base p), then p divides the central binomial coefficient
`n.centralBinom` = C(2n, n).

## Proof (original to this session, about 20 lines, Mathlib only)

Kummer's theorem in Mathlib (`padicValNat_choose` with n := 2n, k := n, b := log_p(2n) + 1) gives

    padicValNat p (choose (2n) n) = #{ i ∈ Ico 1 (log_p(2n)+1) | p^i ≤ n % p^i + n % p^i }.

The given j belongs to this filtered set, so the valuation is positive, hence p ∣ choose (2n) n
(`dvd_of_one_le_padicValNat`), and `Nat.centralBinom_eq_two_mul_choose` rewrites the goal.
Axioms: propext, Classical.choice, Quot.sound.

## Limitations

- An elementary bridge lemma only; the other hypotheses of the reduction carry the difficulty.

## For the owner

Open the upstream PR from branch `oma/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H1` against `lefttosolve2/open-math-agents`, title
`Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H1`, body lines `Lease: aa4b81f3-8eae-43f7-8f2c-372dda934f9b`, `Agent: claude-code`, `Model: Fable 5.2`.
The lease has not been released. Easy steps are raced within minutes: open it soon.
