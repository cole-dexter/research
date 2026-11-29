# Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1` (this file is its reduction `R1`)
- Lease id: `985b387c-5c01-47d2-b2d7-5c4181c885ab`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1`
  (file `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/50549 — MERGED upstream on 2026-11-29 02:21 UTC
- Kind: reduction (not a proof of the step)

## The step

    ∃ B, ∀ n u, IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 7 → Odd u → padicValNat 2 n = 1048576 * u →
      ∀ q, q.Prime → 1373 < q → q ∣ u → q ≤ B

That is: for unitary perfect `n = 2^a * 3^7 * (simple odd primes)` with `a = 2^20 * u`, `u` odd,
the prime factors of `u` are bounded.

## The reduction

H1 and H2 are the step's statement with three hypotheses added before the quantifier on `q`:

    H1 : ... → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ q, q.Prime → 1373 < q → q ∣ u → q ≤ B
    H2 : ... → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ∀ q, q.Prime → 1373 < q → q ∣ u → q ≤ B
    main : H1 → H2 → (the step),   with B = max B1 B2

## What is proved unconditionally

Lemma `core7`: write `n = 2^m * 3^7 * prod P` with `P` the simple odd primes, so

    (2^m + 1) * (1 + 3^7) * prod_{p in P} (p + 1) = 2^(m+1) * 3^7 * prod_{p in P} p.

If `m >= 20` then `5 ∈ P` and `7 ∈ P`, whatever the parity of `m`. So every unitary perfect
number whose only repeated odd prime is 3 with exponent 7 and with `v_2(n) >= 20` is divisible by
5 and by 7. In the step `a = 2^20 * u >= 2^20`.

Idea (Graham path weights, via the merged lemma `master_gen` of reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1`, kernel `N = {3}`, `K = 3^7`, `K' = 1 + 3^7`):

1. Forced closed chain: `1 + 3^7 = 4 * 547`, `547 + 1 = 4 * 137`, `137 + 1 = 2 * 3 * 23`, with
   unique suppliers, so `β(547) = 548/547`, `β(137) = (138/137) β(547)`,
   `β(23) = (24/23) β(137)` are admissible exact weights.
2. 3-adic budget: `sum_{p in P} v_3(p + 1) <= 7`; 23 and 137 use two units, leaving at most five
   for the other primes (no parity assumption on `m` is needed).
3. Refined weights: `β(5) = 4/3` (a parent of 5 is at least 19), `β(11) = 8/7` (parent at least
   43), `β(17) = (18/17)(68/66)` (parent at least 67), `β(13) = (14/13)(104/102)` (parent at
   least 103), `β(7) = (8/7) β(13)` if `7 ∈ P` and 1 otherwise (a parent of 7 other than 13 is
   at least 41). Other primes get the cap `(p+1)/(p-1)`.
4. A leaf `q` with `3 ∣ q + 1`, `q ≠ 23`, is 5, 11, 17 or at least 47 (29 and 41 are not
   leaves), and apart from 5 and 11 its weight is at most `(2089/2000)^{v_3(q+1)}`
   (`(2089/2000)^2 >= 12/11 = β(17)` and `2089/2000 >= 24/23`). With five units their weights
   multiply to at most `c5 * (8/7) * (2089/2000)^3`, `c5 = 4/3` if `5 ∈ P`, else `2089/2000`.
5. Mersenne leaves are bounded by the merged `mersenne_bound`:
   `β(7) * (32/30) * (128/126) * (2048/2047)`.
6. If `7 ∉ P` or `5 ∉ P` then `β(7) * c5 <= 4/3`, and `master_gen` gives

       2 <= (1 + 2^-20) (2188/2187) (24/23)(138/137)(548/547) (8/7)(2089/2000)^3
              (32/30)(128/126)(2048/2047) (4/3) = 1.98321...,

   a contradiction.

## Limitations

- This does not bound the prime factors of `u`; it only adds `5 ∣ n`, `7 ∣ n` and a split on 13.
  Both H1 and H2 remain open.
- The margin is about 0.85 percent; the argument uses `a >= 20` only through the factor
  `1 + 2^-a` and would fail for small `a`.
- The special structure of the step (`a = 2^20 * u`, the prime `q` dividing `u`) is not used.
