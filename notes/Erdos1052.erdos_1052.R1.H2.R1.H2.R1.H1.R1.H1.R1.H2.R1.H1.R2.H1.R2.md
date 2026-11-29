# Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step (target of the reduction): `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1`
- Reduction id: `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2` (file `reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.lean`)
- Lease id: `edb00319-70c3-4d3a-bc0b-2004e02f9b85`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2`
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/50576 — MERGED upstream on 2026-11-29 02:21 UTC

## Setting

Erdős problem 1052 (finiteness of unitary perfect numbers), thin 3967 branch. n is unitary perfect, a = v_2(n),
S is the set of odd primes p with p^2 | n. In this step: a % 32 = 16, the primes of n below 5057 are exactly
2, 3, 5, 7, 19, 31, 223, 607, 3967, every z in S is at least 25000 (so every prime of n below 25000 is simple),
8191 is a simple prime of n, none of 3, 7, 43, 73 divides a, and 65537 = F_4 is in S with exponent e satisfying
16 | e, e % 64 != 32, e % 128 != 64. The step asks for a uniform bound a <= A.

## Method

Write e(z) = n.factorization z. From the balance equation prod_{p | n} (1 + p^e(p)) = 2n, proved in the file:

- ufactor_dvd / layer_dvd: for a prime z | n, z^e(z) + 1 | 2n; if e(z) % 2d = d then z^d + 1 | z^e(z) + 1, so every
  odd prime c | z^d + 1 divides n;
- two_layer_dvd: if a % 2c = c then every odd divisor of 2^c + 1 divides n;
- wl_layer: a prime below 5057 outside the list cannot divide a unitary factor;
- two_sources / dup_layer: 3, 5, 31 have the simple sources 5, 19, 3967 (6 = 2*3, 20 = 4*5, 3968 = 128*31), so they
  cannot divide the unitary factor of any other prime (else 9, 25 or 961 would divide n).

## What is proved unconditionally

1. Seven new excluded divisors of a: none of 17, 31, 41, 83, 95, 109, 229 divides a (excl_all). If u | a then
   a is an odd multiple of 16u, so the prime p below divides 2^(16u) + 1 and hence n; p < 25000 is simple, so
   p + 1 | 2n, and p + 1 has a forbidden prime factor:
   u = 17: p = 5441, 3 | 5442; u = 31: p = 5953, 13 | 5954; u = 41: p = 7873, 31 | 7874;
   u = 83: p = 15937, 13 | 15938; u = 95: p = 12161, 3 | 12162; u = 109: p = 6977, 3 | 6978;
   u = 229: p = 14657, 3 | 14658.
2. The exponent e of 65537 satisfies e % 32 = 16 or 128 | e (split_exp).
3. If e % 32 = 16 then y = 4365089 divides 65537^16 + 1, hence n, and (y_facts): 2 | e(y), y^2 | n,
   e(y) % 16 != 8, e(y) % 32 != 16, e(y) % 64 != 32, e(y) % 256 != 128, e(y) % 1024 != 512, e(y) % 4096 != 2048.
   Witnesses: 17 | y + 1, 97 | y^8 + 1, 193 | y^16 + 1, 769 | y^32 + 1, 257 | y^128 + 1; 13313 | y^512 + 1 where
   13313 is simple and 3 | 13314; 12289 | y^2048 + 1 where 12289 is simple and 5 | 12290.
4. If 128 | e then 65537^128 | n.

## The hypotheses

Both keep every hypothesis of the step and add: for all d in {17, 31, 41, 83, 95, 109, 229}, d does not divide a.

- H1 adds: e % 32 = 16, 2 | e(y), y^2 | n, e(y) % 16 != 8, e(y) % 32 != 16, e(y) % 64 != 32, e(y) % 256 != 128,
  e(y) % 1024 != 512, e(y) % 4096 != 2048 (y = 4365089); conclusion a <= A.
- H2 adds: 128 | e, 65537^128 | n; conclusion a <= A.

main : H1 -> H2 -> (the step), bound max A B.

## Limitations

This is a reduction, not a proof: no bound on a follows. The exclusion list is complete for this method with primes
p < 25000 (every prime p < 25000 with p | 2^(16u) + 1 for odd u was examined by computer; the remaining ones pass
the checks used here). In H1 the exponent of y keeps 2-adic valuation 1, 2, 6, 8, 10 or at least 12; in H2 nothing
is known about a beyond the parent facts. Witnesses were found with sympy and are re-verified by the Lean kernel.

## Slot

Slot R1 of this step is held by another contributor's open upstream pull request 50014 (@survexman), which splits on
whether 5 divides a. This reduction is different (new excluded divisors of a, split on the exponent of 65537), so it
is filed as R2; the file was re-checked under that name (ACCEPTED).
