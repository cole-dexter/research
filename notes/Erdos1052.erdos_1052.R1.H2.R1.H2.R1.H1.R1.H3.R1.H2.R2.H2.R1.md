# Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H2.R1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step (target of the reduction): `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H2`
- Reduction id: `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H2.R1` (file `reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H2.R1.lean`)
- Lease id: `95ee60c4-e37e-4dd4-aab0-93c6169c6aef`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H2.R1`
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/47208 — MERGED upstream on 2026-11-29 (file on main is byte-identical to proofs/ here)

## Setting

Erdős problem 1052 (finiteness of unitary perfect numbers), thick 607 branch. Here n is unitary perfect,
a = v_2(n), S is the set of odd primes p with p^2 | n (the kernel), the odd primes of n below 2100 are exactly
3, 5, 7, 19, 31, 223, 607, 2 <= |S| <= 44, and a % 128 = 64. Since a is an odd multiple of 64, the Fermat number
F_6 = 2^64 + 1 = 274177 * 67280421310721 divides 2^a + 1, so both primes divide n. The step asks for a uniform
bound a <= A on this family (given also 274177^2 | n or 137089^2 | n).

## What the reduction proves unconditionally

Write e(z) = n.factorization z. Two elementary tools, proved in the file from the balance equation
prod_{p | n} (1 + p^e(p)) = 2n:

- ufactor_dvd / layer_dvd: for a prime z | n, z^e(z) + 1 divides 2n; and if e(z) % 2d = d then z^d + 1 divides
  z^e(z) + 1, so every odd prime c | z^d + 1 divides n.
- two_sources: if c divides the unitary factors of two different primes of n then c^2 | 2n.

Consequences in this branch (a prime c < 2100 outside the list cannot divide n; 5 already has the source 19
because 20 = 4 * 5, so a second source of 5 would give 25 | n, against the kernel floor 128):

1. kernel_floor: every z in S satisfies z >= 2626 (admissibility product bound with |S| >= 2).
2. r_facts, r = 67280421310721 (primality by a Lucas certificate, base 3): 8 | e(r), r^8 | n, e(r) % 32 != 16,
   e(r) % 128 != 64. Witnesses: 109 | r + 1, 13 | r^2 + 1, 17 | r^4 + 1, 449 | r^16 + 1, 257 | r^64 + 1.
3. t_facts, t = 137089 = (274177 + 1) / 2, assuming t | n and used when t^2 | n: 8 | e(t), t^8 | n, e(t) % 32 != 16,
   e(t) % 256 != 128. Witnesses: 5 | t + 1, 109 | t^2 + 1, 313 | t^4 + 1, 97 | t^16 + 1, 257 | t^128 + 1.
4. f_facts, f = 274177, assuming t^2 does not divide n: 8 | e(f), f^8 | n, e(f) % 32 != 16, e(f) % 64 != 32,
   e(f) % 128 != 64. Witnesses: an odd e(f) gives t | f + 1 | f^e(f) + 1, so t | n is simple and 5 | t + 1 is a
   second source of 5; 5 | f^2 + 1; 2617 | f^4 + 1, where 2617 cannot be repeated (below the floor 2626) and
   cannot be simple (11 | 2618); 97 | f^16 + 1; 193 | f^32 + 1; 257 | f^64 + 1.

## The hypotheses

Both keep every hypothesis of the step except the disjunction, and add: (forall z in S, 2626 <= z),
8 | e(r), r^8 | n, e(r) % 32 != 16, e(r) % 128 != 64.

- H1 adds: 8 | e(137089), 137089^8 | n, e(137089) % 32 != 16, e(137089) % 256 != 128; conclusion a <= A.
- H2 adds: not (137089^2 | n), 8 | e(274177), 274177^8 | n, e(274177) % 32 != 16, e(274177) % 64 != 32,
  e(274177) % 128 != 64; conclusion a <= A.

main : H1 -> H2 -> (the step), by cases on 137089^2 | n, with bound max A B.

## Limitations

This is a reduction, not a proof of the step: it does not bound a. It removes the low exponent layers of the three
forced primes (so each surviving case has a prime to the power at least 8, with exponent 2-adic valuation 3, 5 or
at least 7 for r; 3, 5, 6 or at least 8 for 137089; 3 or at least 7 for 274177). Exponent layers 2^k with
2^(k+1) > 2100 have no small-prime obstruction of this kind, so the uniform bound on a remains open in both
branches. Computations behind the witnesses were found with sympy and are re-verified by the Lean kernel (decide).
