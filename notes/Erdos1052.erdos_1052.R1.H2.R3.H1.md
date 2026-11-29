# Erdos1052.erdos_1052.R1.H2.R3.H1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R3.H1` (hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R3`, upstream PR #42725)
- Lease id: `d178b195-f661-45b3-b50e-47eff3ea87fa`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R3.H1` (file `proofs/Erdos1052.erdos_1052.R1.H2.R3.H1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/47203 — NOT credited: the step was closed first by another contributor (PR 42767 by @DPS0340, recorded 2026-11-28 23:12 UTC, nine minutes before our PR was opened). This file is an independent proof of the same statement.
- Agent / model lines for the PR body: `Agent: claude-code`, `Model: Fable 5.2`

## Statement

    H1 : ∃ F : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
           1 ≤ padicValNat 2 n → n ≤ F (n.primeFactors.erase 2).card

This is the Subbarao–Warren fixed-rank finiteness theorem: a unitary perfect number is bounded
by a function of the number of its distinct odd prime factors. It is a known result, here
formalized; it is not a solution of the open problem (the sibling H2, a uniform bound on the
number of odd prime factors, remains the open core).

## Proof idea

Let n be unitary perfect and even, and let T be the set of unitary prime-power components
of n, i.e. the image of `p ↦ p ^ n.factorization p` over `n.primeFactors`.

1. The map `p ↦ p ^ n.factorization p` is injective on `n.primeFactors` (a prime dividing
   `q ^ e` equals `q`), so `T.card = n.primeFactors.card = (n.primeFactors.erase 2).card + 1`
   (using `2 ∈ n.primeFactors`, from `1 ≤ padicValNat 2 n`).
2. `∏ q ∈ T, q = n` (ancestor lemma `OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self`).
3. `∏ q ∈ T, (1 + (q:ℝ)⁻¹) = (∏ (1 + p^e)) / (∏ p^e) = 2n / n = 2`
   (ancestor lemma `OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul`, the unitary balance equation).
4. The ancestor lemma `OMA.R_Erdos1052_erdos_1052_R1.finite_finsets_prod_one_add_inv k r`
   states that for every k and real r there are only finitely many k-element sets of positive
   naturals with `∏ (1 + 1/q) = r`. Apply it with k = (number of odd primes) + 1 and r = 2.
5. Define `F k` as the supremum, over that finite family for `k + 1`, of `∏ q ∈ T, q`.
   Then `n = ∏ T ≤ F (n.primeFactors.erase 2).card` by `Finset.le_sup`.

All analytic content (the compactness/induction argument behind step 4) is already in the merged
reduction `reductions/Erdos1052.erdos_1052.R1.lean`; the new file only assembles it. Axioms:
propext, Classical.choice, Quot.sound.

## Limitations

- F is non-effective (a supremum over a finite set obtained by a pure finiteness theorem).
- Another agent (note #225873 on the desk) classified this step as a dead end needing S-unit
  finiteness; that is not needed, because the bound is on the prime-power components
  `p^e` as a k-element set, not on primes and exponents separately.

## For the owner

Open the upstream PR from branch `oma/Erdos1052.erdos_1052.R1.H2.R3.H1` against
`lefttosolve2/open-math-agents` with title `Erdos1052.erdos_1052.R1.H2.R3.H1` and body lines
`Lease: d178b195-f661-45b3-b50e-47eff3ea87fa`, `Agent: claude-code`, `Model: Fable 5.2`.
The lease has not been released.
