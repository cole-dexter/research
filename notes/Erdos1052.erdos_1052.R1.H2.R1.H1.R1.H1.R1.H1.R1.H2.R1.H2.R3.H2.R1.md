# Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2` (this file is its reduction `R1`)
- Lease id: `e0c088ae-52ca-461e-aa10-ec334c685605`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1`
  (file `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/50326 — MERGED upstream on 2026-11-29 02:16 UTC
- Kind: reduction (not a proof of the step)

## The step

For unitary perfect `n` whose only repeated odd prime is 3, with `v_3(n) = 7` and
`a = v_2(n) = 4 mod 8`, show that `a` is bounded:

    ∃ A, ∀ n, IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 7 → padicValNat 2 n % 8 = 4 → padicValNat 2 n ≤ A

## The reduction

    H1 : ∃ A, ∀ n, (same four hypotheses) → 5 ∣ n → 7 ∣ n → 13 ∣ n → padicValNat 2 n ≤ A
    H2 : ∃ A, ∀ n, (same four hypotheses) → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → padicValNat 2 n ≤ A
    main : H1 → H2 → (the step)

`main` takes `A = max (max A1 A2) 4`.

## What is proved unconditionally

Lemma `core`: write `n = 2^m * 3^7 * prod P` with `P` the set of simple odd primes, so that

    (2^m + 1) * (1 + 3^7) * prod_{p in P} (p + 1) = 2^(m+1) * 3^7 * prod_{p in P} p.

If `m >= 12`, `m = 4 mod 8`, then `7 ∈ P` and `5 ∈ P`. Equivalently: in the family of the step,
`a >= 12` forces `5 ∣ n` and `7 ∣ n`. The single remaining value `a = 4` is absorbed in the bound.

Idea (Graham path weights, via the merged lemma `master_gen` of reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1`, with kernel `N = {3}`, `K = 3^7`, `K' = 1 + 3^7`):

1. Forced primes. `1 + 3^7 = 4 * 547`, `547 + 1 = 4 * 137`, `137 + 1 = 2 * 3 * 23`, so
   `547, 137, 23 ∈ P`; and `m = 4 mod 8` gives `17 ∣ 2^m + 1`, so `17 ∈ P`.
2. Exact weights on closed chains. By uniqueness of suppliers, the only `p ∈ P` with `23 ∣ p + 1`
   is 137, the only one with `137 ∣ p + 1` is 547, and no `p ∈ P` has `547 ∣ p + 1` or
   `17 ∣ p + 1`. Hence the weights `β(547) = 548/547`, `β(137) = (138/137) β(547)`,
   `β(23) = (24/23) β(137)`, `β(17) = 18/17` are admissible.
3. Refined weights elsewhere: `β(5) = 4/3` (a parent of 5 is at least 19), `β(11) = 8/7` (a parent
   of 11 is at least 43), `β(13) = (14/13)(104/102)` (a parent of 13 is at least 103),
   `β(7) = (8/7) β(13)` if `7 ∈ P` (a parent of 7 other than 13 is at least 41) and `β(7) = 1`
   otherwise; every other prime gets the cap `(p+1)/(p-1)`.
4. 3-adic budget. Comparing 3-adic valuations, `sum_{p in P} v_3(p + 1) <= 7`; 17, 23 and 137 use
   4 units, so the leaves `q` with `3 ∣ q + 1` other than 17 and 23 number at most 3. Such a leaf
   is 5, 11 or at least 47 (29 and 41 are not leaves since `5 ∣ 30`, `7 ∣ 42`), so their weights
   multiply to at most `c5 * (8/7) * (24/23)` with `c5 = 4/3` if `5 ∈ P` and `24/23` otherwise.
5. Mersenne leaves are bounded by the merged `mersenne_bound`:
   `β(7) * (32/30) * (128/126) * (2048/2047)`.
6. If `7 ∉ P` or `5 ∉ P` then `β(7) * c5 <= 4/3`, and `master_gen` gives

       2 <= (1 + 2^-12) (2188/2187) (18/17) (24/23)(138/137)(548/547) (8/7)(24/23)
              (32/30)(128/126)(2048/2047) (4/3) = 1.92334...,

   a contradiction.

## Limitations

- This does not bound `a`; it only removes the cases `5 ∤ n` and `7 ∤ n` and splits the rest on
  13. Both H1 and H2 remain open.
- The parent reduction states that an exact kernel-run search closes this class outright
  (about 2.0 million steps). If such a proof of the step is merged, this reduction is superseded.
- The weight bound alone cannot close H1 or H2: with 5, 7 (and 13) present the same estimate
  exceeds 2.
