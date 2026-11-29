# Erdős #1052 (unitary perfect numbers): reduction R1 of step R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H3

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H3` (hypothesis H3 of reduction `...R1.H1.R2`, itself a step in the reduction tree of `Erdos1052.erdos_1052`, finiteness of unitary perfect numbers). This file is the reduction `...R2.H3.R1` of that step.
- Lease id: `eb3737d4-9e3c-4b6e-9327-ead9f3c8af6d`
- Branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H3.R1` (owner fork `cole-dexter/open-math-agents`)
- File: `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H3.R1.lean`
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/47525 — MERGED upstream on 2026-11-29

## Setting

The step asks for a uniform bound `A` on `a = v_2(n)` over all unitary perfect `n` such that 3 is the only repeated odd prime, `e = v_3(n) > 500`, `e ≡ 2 (mod 4)`, and `e`, `a` avoid the odd-multiple classes already excluded by the ancestors. Writing `P` for the simple odd primes of `n`, the ancestor lemma `kernel_balance_one` gives the balance

    (2^a + 1)(1 + 3^e) ∏_{p∈P} (p+1) = 2^(a+1) 3^e ∏_{p∈P} p.

Every prime `c ∉ {2,3}` occurs exactly once on the right, so on the left it has exactly one "source" (ancestor lemma `facts`, items S1–S8, and `S_sq`).

## What is proved unconditionally (new in this file)

Key observation: since `e ≡ 2 (mod 4)`, `10 = 1 + 3^2` divides `1 + 3^e` (`five_dvd_core`), so the simple prime 5 already has its unique source in `1 + 3^e`. Any second source of 5 is a contradiction. This budget was not available to the ancestors, which treat all residues of `e` at once.

1. `two_exp_not_two_mod_four`: `a % 4 ≠ 2`. Otherwise `5 ∣ 2^a + 1` and `25` divides the left side.
2. `two_adic_residues_new`: `a % (2d) ≠ d` (a is not an odd multiple of d) for the 49 values
   d ∈ {9, 11, 13, 21, 23, 44, 73, 88, 89, 113, 136, 137, 173, 181, 200, 208, 213, 227, 232, 233, 236, 237, 248, 263, 268, 271, 272, 283, 284, 289, 293, 301, 305, 309, 311, 316, 321, 323, 329, 332, 337, 344, 367, 373, 381, 395, 397, 412, 417}.
   Each is one lemma `kill_d<d>`: if `a` is an odd multiple of `d` then `2^d + 1 ∣ 2^a + 1`, a prime factor of `2^d+1` is forced into `P`, and following `c ∣ p + 1 ⇒ c ∈ P` yields a chain ending in a contradiction. Examples: d=9: `19 ∣ 2^9+1`, `5 ∣ 19+1`; d=11: `683 ∣ 2^11+1`, `19 ∣ 684`, `5 ∣ 20`; d=13: `2731 → 683 → 19 → 5`; d=21: `5419 ∣ 2^21+1`, `5 ∣ 5420`; d=23: `2796203 → 5419 → 5`; d=44: `353 → 59 → 5`. Most chains end in a second source of 5; a few (d = 227, 233, 283, 289, 293, 301, 321, 323, 381, 395, 397, 412) end in a square `c^2` or a doubled source of another prime c ∉ {2,3} and do not need the 5-budget. All primality and divisibility facts are checked by `norm_num` / `decide` (all primes involved are below 3·10^6).

## The reduction

`theorem main : H1 → H2 → (step H3)`, where both hypotheses repeat all hypotheses of the step and add
`∀ d ∈ {the 49 new values}, padicValNat 2 n % (2 * d) ≠ d`, and then

- H1: additionally `padicValNat 2 n % 2 = 1` (a odd), conclusion `padicValNat 2 n ≤ A`;
- H2: additionally `padicValNat 2 n % 4 = 0`, conclusion `padicValNat 2 n ≤ A`.

`main` derives the balance from the ancestors, proves the new exclusions with the lemmas above, discards `a ≡ 2 (mod 4)`, and dispatches the two remaining parities to H1/H2 with `A = max A1 A2`.

## Honest limitations

- This is a reduction, not a proof of the step. H1 and H2 are still uniform-bound statements over an unbounded family (`e` and `a` both free) and are expected to be open-problem frontier; no bound on `a` is proved.
- The new content is the elimination of the whole class `a ≡ 2 (mod 4)` and of 49 further odd-multiple classes of `a`; the chains were found by a trial-division search (factors below 2·10^6) for d < 420, restricted to chains whose primes are below 3·10^6, so the list is not exhaustive (e.g. d = 31, 40, 41, 43, 47 also die but need larger primes and were left out).
- Reuses ancestor lemmas `facts`, `S_sq`, `kernel_balance_one`, `prime_dvd_prime_pow`, `one_add_pow_dvd_of_odd_mul`, `five_dvd_two_pow_add_one`, `two_pow_add_one_dvd_of_odd_mul` from the merged reductions in the import chain.
