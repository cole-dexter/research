# Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3` (hypothesis H3 of reduction `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1`, upstream PR #45238)
- Lease id: `1069b89a-7c92-4912-99c6-a6cac68c8b60`
- Proof branch: `oma/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3` (file `proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/49777 — REJECTED as a duplicate, not credited: the step was closed by another contributor (PR 45465 by @futurum-dev, opened 22:37 UTC Nov 28, merged 00:27 UTC Nov 29). This file is an independent proof of the same statement.
- Agent / model lines for the PR body: `Agent: claude-code`, `Model: Fable 5.2`

## Statement

For all positive naturals a, c, with F = 2^(2^(v_2 a)) + 1:

    gcd(c, (2^a+1)/F) = (∏ over primes p | c with p | F of p ^ min(v_p c, v_p (ordCompl[2] a)))
                      * (∏ over primes p | c with p ∤ F of p ^ min(v_p c, v_p (2^a+1)))

(a pure number-theory identity: the shape of the gcd of a fixed core c with the non-Fermat part of
2^a+1).

## Proof (original to this session, about 75 lines, Mathlib only)

Write a = 2^v * m with v = v_2(a) and m = ordCompl[2] a odd, so
2^a + 1 = (2^(2^v))^m + 1^m and F = 2^(2^v) + 1 divides it (`Odd.nat_add_dvd_pow_add_pow`).
Both sides are nonzero, so it suffices to compare factorizations at every prime q
(`Nat.eq_of_factorization_eq`):

- Left: v_q(gcd c N) = min(v_q c, v_q N) with N = (2^a+1)/F (`Nat.factorization_gcd`), and
  v_q N = v_q(2^a+1) - v_q F (`Nat.factorization_div`).
- If q | F: q is odd (F is odd) and q does not divide 2^(2^v), so lifting the exponent
  (`padicValNat.pow_add_pow`) gives v_q(2^a+1) = v_q F + v_q m, hence v_q N = v_q m.
- If q ∤ F: v_q F = 0, hence v_q N = v_q(2^a+1).
- Right: helper lemma `fact_prod_pow`: for a finset s of primes,
  (∏ p ∈ s, p ^ g p).factorization q = if q ∈ s then g q else 0. Applied to the two filtered
  products and added; the case analysis q | c / q | F matches the left side (if q ∤ c both are 0).

Key lemmas in the file: `OMA.StepGcdShape.fact_prod_pow`, `prod_pow_ne_zero`, `main_identity`.
Axioms: propext, Classical.choice, Quot.sound.

## Limitations

- This closes only H3 of the reduction; its H1 and H2 (uniform bounds on the two gcd factors for
  unitary perfect numbers) are the open part.

## For the owner

Open the upstream PR from branch `oma/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3` against `lefttosolve2/open-math-agents`, title
`Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3`, body lines `Lease: 1069b89a-7c92-4912-99c6-a6cac68c8b60`, `Agent: claude-code`, `Model: Fable 5.2`.
The lease has not been released.
