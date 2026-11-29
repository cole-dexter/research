# Erdős #1052 (unitary perfect numbers): reduction R1 of step R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2` (hypothesis H2 of reduction `...R1.H2.R1`, a step in the reduction tree of `Erdos1052.erdos_1052`, finiteness of unitary perfect numbers). This file is the reduction `...H2.R1.H2.R1` of that step.
- Lease id: `45cdc125-1c6c-44aa-892a-f68ba26ccb77`
- Branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1` (owner fork `cole-dexter/open-math-agents`)
- File: `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean`
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/47528 — MERGED upstream on 2026-11-29

## Setting

The step asks for a uniform bound `A` on `a = v_2(n)` over all unitary perfect `n` in which 3 is the only repeated odd prime, `e = v_3(n) > 800`, `e ≡ 4 (mod 8)`, and `a`, `e` avoid the residue classes already excluded by the ancestors. With `P` the simple odd primes of `n` (ancestor lemma `balance_of_only_three`):

    (2^a + 1)(1 + 3^e) ∏_{p∈P} (p+1) = 2^(a+1) 3^e ∏_{p∈P} p,

and every prime `c ∉ {2,3}` has exactly one source on the left (ancestor lemma `facts`, items S1–S8).

## What is proved unconditionally (new in this file)

Since `e ≡ 4 (mod 8)`, `82 = 1 + 3^4` divides `1 + 3^e` (`dvd_41_three_pow`, ancestor), so the simple prime 41 has its source in `1 + 3^e`, and the simple prime 7 has its source in `41 + 1 = 42`. The parent reduction used this "7-budget" only for seed primes `r ≡ 6 (mod 7)` dividing `2^a + 1` directly and for `d = 6, 16`. Here it is pushed through chains.

`two_adic_residues_new`: `a % (2d) ≠ d` (a is not an odd multiple of d) for the 45 values
d ∈ {15, 17, 19, 202, 206, 214, 218, 226, 227, 232, 233, 236, 239, 244, 248, 253, 254, 263, 268, 274, 278, 283, 284, 296, 298, 299, 316, 326, 331, 332, 337, 344, 367, 373, 382, 386, 394, 397, 412, 419, 421, 436, 446, 454, 458}.

Each is one lemma `kill_d<d>`: if `a` is an odd multiple of `d` then `2^d + 1 ∣ 2^a + 1`, a prime of `2^d + 1` is forced into `P`, and following `c ∣ p + 1 ⇒ c ∈ P` gives a contradiction:
- second source of 7 (needs `e ≡ 4 mod 8`): d = 15 (`331 ∣ 2^15+1`, `83 ∣ 332`, `7 ∣ 84`), 17 (`43691 → 331 → 83 → 7`), 19 (`174763 → 43691 → 331 → 83 → 7`), 206, 236, 239, 274, 296, 299, 316, 331, 332, 344, 373, 421, 436;
- second source of 41 (needs `e ≡ 4 mod 8`): d = 233, 244, 419;
- class-independent kills (a square `c²` dividing some `p+1`, or a prime such as 5 with two sources), which hold for any `e` but were not among the excluded classes of this step: d = 202, 214, 218, 226, 227, 232, 248, 253, 254, 263, 268, 278, 283, 284, 298, 326, 337, 367, 382, 386, 394, 397, 412, 446, 454, 458.
All primality and divisibility facts are checked by `norm_num` / `decide`; all chain primes are below 3·10^6.

The small values 15, 17, 19 are the most useful: in this class `a` has no odd multiple structure over 15, 17 or 19 (for odd `a`: `15 ∤ a`, `17 ∤ a`, `19 ∤ a`).

## The reduction

`theorem main : H1 → H2 → (step H2)`. Both hypotheses repeat all hypotheses of the step (written on one line with compact set literals because of the 2000-character limit on hypotheses), add
`∀ d ∈ {the 45 new values}, padicValNat 2 n % (2 * d) ≠ d`, and then

- H1: additionally `padicValNat 2 n % 2 = 1`, conclusion `padicValNat 2 n ≤ A`;
- H2: additionally `padicValNat 2 n % 2 = 0`, conclusion `padicValNat 2 n ≤ A`.

`main` takes `A = max A1 A2`, derives the balance, proves the new exclusions and dispatches on the parity of `a`.

## Honest limitations

- A reduction, not a proof of the step: H1 and H2 are still uniform-bound statements over an unbounded family and are expected to be open-problem frontier. No bound on `a` is proved.
- The parity split itself carries no mathematics; the content is the 45 newly excluded classes. The list comes from a trial-division search (prime factors below 2·10^6) for d < 460, restricted to chains with primes below 3·10^6, and is not exhaustive.
- Reuses ancestor lemmas `facts`, `prime_dvd_prime_pow`, `two_pow_add_one_dvd_of_odd_mul`, `balance_of_only_three`, `dvd_41_three_pow`.
