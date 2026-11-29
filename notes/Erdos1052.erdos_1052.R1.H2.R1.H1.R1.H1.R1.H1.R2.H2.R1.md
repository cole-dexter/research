# Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2` (this file is its reduction `R1`)
- Lease id: `8c3e3665-ee24-4416-8542-c63eec96d611`
- Proof branch: `oma/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1`
  (file `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/50328 — NOT merged: another contributor's reduction under the same id (.R1) was merged first; its content is different (a fixed abundance-gap statement over finite prime supports). Not resubmitted.
- Kind: reduction (not a proof of the step)

## The step

For unitary perfect `n` whose only repeated odd prime is 3, with `e = v_3(n)` equal to 5 or 7,
`a = v_2(n)` odd, `a` not an odd multiple of any `d` in an explicit sieve list, and
`(sum over primes p | a with p = 2 mod 3 of v_p(a)) + 1 <= e`: show that `a` is bounded.

## The reduction

H1 and H2 are the step's statement with all of its hypotheses kept and three more added:

    H1 : ... → 5 ∣ n → 7 ∣ n → 13 ∣ n → padicValNat 2 n ≤ A
    H2 : ... → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → padicValNat 2 n ≤ A
    main : H1 → H2 → (the step),   with A = max (max A1 A2) 5

## What is proved unconditionally

Lemmas `core5` and `core7`: write `n = 2^m * 3^e * prod P` with `P` the simple odd primes, so

    (2^m + 1) * (1 + 3^e) * prod_{p in P} (p + 1) = 2^(m+1) * 3^e * prod_{p in P} p.

If `e` is 5 or 7, `m` is odd and `m >= 7`, then `5 ∈ P` and `7 ∈ P`. So in the family of the
step, `a >= 7` forces `5 ∣ n` and `7 ∣ n`; the values `a <= 5` are absorbed in the bound.
Only the parity of `a` is used; the sieve hypotheses are carried along unused.

Idea (Graham path weights, via the merged lemma `master_gen` of reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1`, kernel `N = {3}`, `K = 3^e`, `K' = 1 + 3^e`):

1. 3-adic budget. `m` odd gives `3 ∣ 2^m + 1`, so comparing 3-adic valuations,
   `sum_{p in P} v_3(p + 1) <= e - 1`.
2. Forced closed chains with exact weights.
   - `e = 5`: `1 + 3^5 = 4 * 61`, `61 + 1 = 2 * 31`; the only parent of 31 is 61 and 61 has no
     parent, so `β(61) = 62/61`, `β(31) = (32/31)(62/61)`.
   - `e = 7`: `1 + 3^7 = 4 * 547`, `547 + 1 = 4 * 137`, `137 + 1 = 2 * 3 * 23`; so
     `β(547) = 548/547`, `β(137) = (138/137) β(547)`, `β(23) = (24/23) β(137)`, and 23, 137
     use two units of the budget.
3. Refined weights elsewhere: `β(5) = 4/3` (a parent of 5 is at least 19), `β(11) = 8/7` (parent
   at least 43), `β(13) = (14/13)(104/102)` (parent at least 103), `β(7) = (8/7) β(13)` if
   `7 ∈ P` and 1 otherwise (a parent of 7 other than 13 is at least 41); for `e = 5` also
   `β(23) = (24/23)(138/136)` (parent at least 137). Other primes get the cap `(p+1)/(p-1)`.
4. Leaves `q` with `3 ∣ q + 1` (other than the forced 23 when `e = 7`) carry at most 4 units.
   Such a leaf is 5, 11, 17, 23 or at least 47 (29 and 41 are not leaves), and apart from 5 and 11
   its weight is at most `(1061/1000)^{v_3(q+1)}`. Hence their weights multiply to at most
   `c5 * (8/7) * (1061/1000)^2`, with `c5 = 4/3` if `5 ∈ P` and `1061/1000` otherwise.
5. Mersenne leaves are bounded by the merged `mersenne_bound`.
6. If `7 ∉ P` or `5 ∉ P` then `β(7) * c5 <= 4/3`, and `master_gen` gives `2 <=` a product equal
   to 1.85108... (`e = 5`) or 1.97449... (`e = 7`), a contradiction.

## Limitations

- This does not bound `a`; it removes the cases `5 ∤ n` and `7 ∤ n` and splits the rest on 13.
  Both H1 and H2 remain open.
- The weight bound alone cannot close H1 or H2: with 5 and 7 present the same estimate exceeds 2.
- The margin for `e = 7` is about 1.3 percent, so the argument does not extend to `a = 5` there.
