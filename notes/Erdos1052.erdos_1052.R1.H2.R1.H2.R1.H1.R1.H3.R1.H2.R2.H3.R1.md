# Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step (target of the reduction): `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3`
- Reduction id: `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1` (file `reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.lean`)
- Lease id: `a3aa2f22-e540-4106-8fb3-ac98a9901b8d`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1`
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/50330 — MERGED upstream on 2026-11-29 02:16 UTC

## Setting

Erdős problem 1052 (finiteness of unitary perfect numbers), thick 607 branch. n is unitary perfect, a = v_2(n),
S is the set of odd primes p with p^2 | n, the primes of n below 2100 are exactly 2, 3, 5, 7, 19, 31, 223, 607,
2 <= |S| <= 44, and 128 | a. The step asks for a uniform bound a <= A on this family.

## Method

Write e(z) = n.factorization z. From the balance equation prod_{p | n} (1 + p^e(p)) = 2n:

- for a prime z | n, z^e(z) + 1 divides 2n; if e(z) % 2d = d then z^d + 1 divides z^e(z) + 1, so every odd
  prime c | z^d + 1 divides n (layer_dvd);
- if c divides the unitary factors of two different primes of n then c^2 | 2n (two_sources); since 3, 5, 7 have
  the simple sources 5, 19, 223 (6 = 2*3, 20 = 4*5, 224 = 32*7), a second source would put 3, 5 or 7 in S,
  against the floor 128 (dup_layer);
- a prime c < 2100 outside the list cannot divide n (wl_layer);
- if a % 2c = c then every odd divisor of 2^c + 1 divides n (fermat_layer_dvd).

## What is proved unconditionally

- kernel_floor: every z in S is at least 2626.
- Case a % 256 = 128 (F_7 = q1 * q2, q1 = 59649589127497217, q2 = 5704689200685129054721, both prime by
  Lucas certificates): 16 | e(q1), q1^16 | n, e(q1) % 128 != 64, e(q1) % 256 != 128
  (733 | q1+1, 17 | q1^2+1, 97 | q1^4+1, 113 | q1^8+1, 1409 | q1^64+1, 257 | q1^128+1);
  8 | e(q2), q2^8 | n, e(q2) % 128 != 64, e(q2) % 256 != 128
  (7 | q2+1, 277 | q2^2+1, 17 | q2^4+1, 769 | q2^64+1, 257 | q2^128+1).
- Case a % 512 = 256 (g = 1238926361552897 | F_8): 8 | e(g), g^8 | n, e(g) % 32 != 16, e(g) % 64 != 32
  (3 | g+1, 5 | g^2+1, 17 | g^4+1, 929 | g^16+1, 257 | g^32+1).
- Case a % 1024 = 512 (u = 2424833 and w = 7455602825647884208337395736200454918783366342657, both prime
  factors of F_9; w prime by a Lucas certificate chain through 43226490359557706629, 514601075709020317,
  1143290228161321 and smaller primes): 4 | e(u), u^4 | n, e(u) % 16 != 8, e(u) % 256 != 128
  (107 | u+1, 13 | u^2+1, 97 | u^8+1, 257 | u^128+1); 64 | e(w), w^64 | n
  (3 | w+1, 5 | w^2+1, 41 | w^4+1, 17 | w^8+1, 257 | w^16+1, 193 | w^32+1).
- Case 1024 | a: with a = 2^s * m, m odd, s >= 10, there is a prime r = 2 mod 3 dividing the Fermat number F_s;
  it lies in S, has even exponent, and r = b * 2^(s+2) + 1 (seed_facts).

## The hypotheses

Each Hk keeps every hypothesis of the step and adds (forall z in S, 2626 <= z), then:

- H1: a % 256 = 128, 16 | e(q1), q1^16 | n, e(q1) % 128 != 64, e(q1) % 256 != 128, 8 | e(q2), q2^8 | n,
  e(q2) % 128 != 64, e(q2) % 256 != 128; conclusion a <= A.
- H2: a % 512 = 256, 8 | e(g), g^8 | n, e(g) % 32 != 16, e(g) % 64 != 32; conclusion a <= A.
- H3: a % 1024 = 512, 4 | e(u), u^4 | n, e(u) % 16 != 8, e(u) % 256 != 128, 64 | e(w), w^64 | n; conclusion a <= A.
- H4: 1024 | a, and for all s, m with 10 <= s, m odd, a = 2^s * m, and a prime r in S with r % 3 = 2,
  r | F_s, r = b * 2^(s+2) + 1 for some b, e(r) even; conclusion a <= A.

main : H1 -> H2 -> H3 -> H4 -> (the step), bound max (max A B) (max C D).

## Relation to earlier work and limitations

The split by a % 1024 and part of these conclusions were already made for a different step of the tree in
reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1 (q1^16, q2^8, g^8, u^4 with fewer excluded
residues). New here for this step: the whole split, and beyond the earlier file the exclusions e(q1) % 256 != 128,
e(q2) % 256 != 128, e(u) % 256 != 128 and the fact w^64 | n for the 49-digit factor of F_9.
This is a reduction, not a proof: no bound on a follows. Exponent layers 2^k with 2^(k+1) > 2100 have no
small-prime obstruction of this kind, and the case 1024 | a only produces a seed prime of an unfactored Fermat number.
