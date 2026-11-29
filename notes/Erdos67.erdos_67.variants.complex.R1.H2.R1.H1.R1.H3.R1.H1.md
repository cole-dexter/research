# Dyadic prime reciprocal sums: `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3.R1.H1`

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3.R1.H1`
- Root problem: `Erdos67.erdos_67.variants.complex` (the Erdős discrepancy problem, complex variant; Tao 2016)
- Lease: none
- Proof branch: `oma/Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3.R1.H1` on `cole-dexter/open-math-agents` (file `proofs/Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3.R1.H1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); NOT submitted upstream: the parent step ...R1.H2.R1.H1.R1.H3 was proved directly by another contributor (upstream PR 47401, solved 01:12 UTC Nov 29) while this was in progress, so this step no longer contributes to closing the root. Archived here as a verified lemma.
- Is the root problem now fully closed? **No.** The root still has several unproved steps (`R1.H2.R1.H1.R1.H1`, `R1.H2.R1.H2`, `R1.H2.R2.H1`, `R1.H2.R2.H2`, and the sibling `...H3.R1.H2`, the additive-energy bound).
- **Important caveat on value.** The parent step `...R1.H2.R1.H1.R1.H3` was proved directly by another contributor (@SystemSculpt, upstream PR #47401, recorded as solved at 2026-11-29 01:12 UTC, i.e. while this proof was being written). This step is therefore no longer needed to close its parent; it remains listed as an unsolved step on its own, and this file proves exactly that step. The owner should decide whether a PR is still worthwhile.

## Statement

For every real `δ` with `0 < δ ≤ 1/4` there is `H₀ ≥ 2` such that for every integer `H ≥ H₀`, writing

    P_H = { p prime : ⌈δH/2⌉ ≤ p ≤ ⌊δH⌋ },

we have

    1 / (4 log H)  ≤  Σ_{p ∈ P_H} 1/p  ≤  2 / log H.

(By the prime number theorem the sum is asymptotic to `log 2 / log H ≈ 0.693 / log H`; the step asks only for the two explicit constants `1/4` and `2`.)

## Context and attribution

- The known theorem: T. Tao, *The Erdős discrepancy problem*, Discrete Analysis 2016:1 — every `f : ℕ → S¹` has unbounded discrepancy along homogeneous progressions.
- The reduction defining this step, `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3.R1`, is by @FransDevelopment (upstream PR #42510). It splits "Hypothesis 3" of the two-point logarithmic Elliott reduction (reductions higher in the chain are credited in their files to @yuka30240 and @LordMike) into (H1) this reciprocal-sum estimate and (H2) an additive-energy bound for primes in the same interval.
- The mathematics of this step is classical Chebyshev theory (Chebyshev 1852; the presentation follows the standard "log n! and the von Mangoldt function" argument, e.g. Hardy–Wright ch. XXII, Tenenbaum I.1).

## Proof

Notation: `Λ` von Mangoldt, `ψ(x) = Σ_{d ≤ x} Λ(d)`, `θ(x) = Σ_{p ≤ x} log p`, `T(n) = log n!`. All divisions `n/k` of naturals are floors.

**Lemma 1 (Legendre/Chebyshev identity).** For `m ≤ n`, `T(m) = Σ_{d=1}^{n} Λ(d) ⌊m/d⌋`.
Proof: `log k = Σ_{d | k} Λ(d)` (Mathlib `vonMangoldt_sum`), sum over `k ≤ m`, exchange the sums, and count multiples of `d` up to `m`.

**Lemma 2 (upper bound for an interval).** `ψ(n) − ψ(n/2) ≤ T(n) − 2T(n/2) ≤ n log 2 + log(n+1)`.
Proof: by Lemma 1, `T(n) − 2T(n/2) = Σ_d Λ(d) (q − 2⌊q/2⌋)` with `q = ⌊n/d⌋`; the coefficient is `≥ 0`, and equals `1` when `n/2 < d ≤ n` (then `q = 1`). The second inequality is `n! = C(n, n/2) · (n/2)! · (n − n/2)! ≤ 2ⁿ (n+1) ((n/2)!)²`.

**Lemma 3 (lower bound for an interval; the key combination).**
`T(n) − 2T(n/2) − T(n/3) + 2T(n/6) ≤ ψ(n) − ψ(n/2) + ψ(n/7)`.
Proof: by Lemma 1 the left side is `Σ_d Λ(d) c(⌊n/d⌋)` with `c(q) = q − 2⌊q/2⌋ − ⌊q/3⌋ + 2⌊q/6⌋ = (q mod 2) − (⌊q/3⌋ mod 2)`. This function has period 6 with values `c(0..5) = 0, 1, 0, 0, −1, 0`. Hence `c(q) ≤ 1` always, `c(q) ≤ 0` for `2 ≤ q ≤ 6`, and `c(1) = 1`. Splitting `d` into `d ≤ n/7` (`q ≥ 7`), `n/7 < d ≤ n/2` (`2 ≤ q ≤ 6`) and `n/2 < d ≤ n` (`q = 1`) gives the claim termwise.

**Lemma 4 (Stirling, elementary form).** `n log n − n ≤ T(n) ≤ (n+1) log(n+1) − n`, by induction using `log(1+u) ≤ u` and `log x ≥ 1 − 1/x`.
Consequently, for `n ≥ 6`,

    T(n) − 2T(n/2) − T(n/3) + 2T(n/6)  ≥  (2/3)(log 2) n − 5 log(n+6) − 12.

(The main term is `n (log 2 + (log 3)/3 − (log 6)/3) = (2/3) n log 2`; floors cost `O(log n)`.)

**Proposition (both Chebyshev bounds on a dyadic interval).** For `n ≥ 10¹⁴` and `m = ⌊n/2⌋`,

    n/4  ≤  θ(n) − θ(m)  ≤  3n/4.

Proof. Mathlib supplies `θ ≤ ψ`, `ψ(x) − θ(x) ≤ 2√x log x` and `ψ(x) ≤ (log 4) x + 2√x log x`. Lower bound: by Lemmas 3–4,
`θ(n) − θ(m) ≥ ψ(n) − ψ(m) − 2√n log n ≥ (2/3)(log 2) n − ψ(n/7) − 5 log(n+6) − 12 − 2√n log n ≥ (8/21)(log 2) n − E(n)`, where `E(n) = 5 log(n+6) + 12 + 4√n log n`, and `(8/21) log 2 > 0.264`. Upper bound: by Lemma 2, `θ(n) − θ(m) ≤ ψ(n) − ψ(m) + 2√m log m ≤ (log 2) n + E(n)` and `log 2 < 0.6932`. Finally `E(n) ≤ n/100` for `n ≥ 10¹⁴`: with `t = n^{1/4} ≥ 3000` one has `log n = 4 log t ≤ 4t`, so `E(n) ≤ 16 t³ + 20 t + 17 ≤ t⁴/100`.

**Proof of the step.** Put `y = δH`, `n = ⌊y⌋`, `m = ⌊n/2⌋ = ⌊y/2⌋`, and take
`H₀ = max(2, ⌈(10¹⁴ + 1)/δ⌉, ⌈(4/δ)¹⁰⌉)`, so `n ≥ 10¹⁴` and `n ≤ y ≤ H`.

*Lower bound.* Every prime `p ∈ (m, n]` lies in `P_H`, and `1/p ≥ log p / (n log n)` for `p ≤ n`. Hence
`Σ_{P_H} 1/p ≥ (θ(n) − θ(m)) / (n log n) ≥ 1/(4 log n) ≥ 1/(4 log H)`.

*Upper bound.* Every `p ∈ P_H` satisfies `p ≥ ⌈y/2⌉ ≥ m`, so `P_H ⊆ {m} ∪ {primes in (m, n]}`, and `1/p ≤ log p / (m log m)` for `p ≥ m`. Hence
`Σ_{P_H} 1/p ≤ 1/m + (θ(n) − θ(m)) / (m log m) ≤ 1/m + (3n/4)/(m log m)`.
Since `3n ≤ 7m` and `20 log m ≤ m`, this is at most `(1/20 + 7/4)/log m = (9/5)/log m`. Finally `m ≥ y/4 = δH/4` and `H ≥ (4/δ)¹⁰` give `m¹⁰ ≥ H⁹`, i.e. `log m ≥ (9/10) log H`, so the sum is at most `2/log H`. ∎

## What is original here and what is assembled

- Assembled from Mathlib: `ArithmeticFunction.vonMangoldt_sum`, the definitions and the three inequalities on `Chebyshev.psi` / `Chebyshev.theta` quoted above, `Nat.choose_le_two_pow`, `Real.log_two_gt_d9` / `Real.log_two_lt_d9`, and elementary real analysis.
- Written for this file: Lemmas 1–4, the Proposition, and the final assembly. Mathlib's own Chebyshev bounds (`ψ(x) ≥ x log 2 − …`, `ψ(x) ≤ x log 4 + …`) are too weak for a dyadic interval (they give `θ(n) − θ(n/2) ≥ 0·n`); the period-6 combination `T(n) − 2T(n/2) − T(n/3) + 2T(n/6)` of Lemma 3 is what yields a positive constant (`(8/21) log 2 ≈ 0.264 > 1/4`) without proving Chebyshev's sharper `ψ(x) ≤ 1.106 x`. The combination itself is classical in spirit (it is a truncated form of Chebyshev's device); its use with the constants above was worked out for this step.
- Nothing is taken from other contributors' proof files. The reduction file is imported only for the definition of the hypothesis.

## Limitations

- The threshold `H₀` is explicit but enormous (`≥ 10¹⁴/δ` and `≥ (4/δ)¹⁰`); no attempt was made to optimise it.
- The constants `1/4` and `2` are those of the step; the method gives roughly `0.264` and `1.4` in their place, not the true `log 2`.
- This step alone does not advance the root problem any more, because its parent step has meanwhile been proved directly (see the caveat above).
