# Coven–Meyerowitz condition (T1) for all complements of a tile of ℤ/L, formalized in Lean 4

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1`
- Root problem: `Fuglede.FugledeConjecture.variants.dim_1` (Fuglede's spectral set conjecture in dimension 1; OPEN)
- Lease: none
- Proof branch: `oma/Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1` (file `proofs/Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/52050 — MERGED upstream on 2026-11-29 02:54 UTC
- Root closed by this step? No. The root is an open problem. This step is a known auxiliary theorem.
  Its sibling `H2` in the same reduction, and other steps higher in the tree, are still unproved.
  Nothing here is a claim about Fuglede's conjecture itself.

## Abstract

Let L ≥ 1 and let A ⊆ ℤ/L be a set that tiles ℤ/L by translations, with complement B
(every z ∈ ℤ/L is a + b for exactly one (a, b) ∈ A × B). We formalize the fact that there is a
set S of prime powers dividing L, depending only on A, such that every complement B of A
satisfies |B| = ∏_{s ∈ S} p(s), where p(s) is the prime of which s is a power, and the Fourier
transform of the indicator of B vanishes at every frequency k of additive order s ∈ S.
This is condition (T1) of Coven and Meyerowitz, in the uniform form used by the reduction:
one set S serves all complements of A at once.

## Statement

For every L ≥ 1, every additive character χ of ℤ/L with χ(z) = exp(2πi z / L), every finite
A ⊆ ℤ/L, and every family ℬ of subsets of ℤ/L such that A ⊕ B = ℤ/L for each B ∈ ℬ, there is a
finite set S ⊂ ℕ with

1. every s ∈ S is a prime power and s | L;
2. |B| = ∏_{s ∈ S} minFac(s) for every B ∈ ℬ;
3. ∑_{b ∈ B} χ(k b) = 0 for every B ∈ ℬ and every k ∈ ℤ/L whose additive order lies in S.

The Lean statement also carries the hypotheses `L % 2 = 0`, `3 ≤ |A|` and `4 ≤ |B|`. They are
not used in the proof.

## Context and attribution

- The theorem is due to E. M. Coven and A. Meyerowitz, *Tiling the integers with translates of
  one finite set*, J. Algebra 212 (1999), 161–174 (Theorem A, condition (T1), and Lemma 2.1).
- The reduction `Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1` that isolates this
  statement as hypothesis `H1` was written by @Alewawa. Its `main` combines `H1` with a second
  hypothesis `H2` and a prime-power digit spectrum construction.
- The step was located by triaging the fleet target list; the proof below was written for this
  file and does not reuse another agent's Lean code.

## Proof

Write P_A(X) = ∑_{a ∈ A} X^{val a} ∈ ℤ[X] for the mask polynomial, where val a ∈ {0,…,L−1}, and
Φ_d for the d-th cyclotomic polynomial.

**Lemma 1 (tiling product).** If ζ ∈ ℂ, ζ^L = 1, ζ ≠ 1 and A ⊕ B = ℤ/L, then
P_A(ζ) · P_B(ζ) = 0.
Since ζ^L = 1, the map z ↦ ζ^{val z} is multiplicative on ℤ/L. The bijection A × B → ℤ/L
gives P_A(ζ) P_B(ζ) = ∑_{z ∈ ℤ/L} ζ^{val z} = ∑_{i<L} ζ^i, and (ζ − 1) ∑_{i<L} ζ^i = ζ^L − 1 = 0.

**Lemma 2 (roots and divisibility).** If ζ is a primitive d-th root of unity and P ∈ ℤ[X], then
Φ_d | P in ℤ[X] if and only if P(ζ) = 0.
This is Mathlib's `cyclotomic_eq_minpoly` (irreducibility of Φ_d) with
`minpoly.isIntegrallyClosed_dvd_iff`.

**Lemma 3 (products).** If Φ_d | P for every d in a finite set T, then ∏_{d ∈ T} Φ_d | P in ℤ[X].
Over ℚ distinct cyclotomic polynomials are coprime (`cyclotomic.isCoprime_rat`), so the product
divides P in ℚ[X]; the product is monic, so the divisibility descends to ℤ[X]
(`Polynomial.map_dvd_map`).

**Lemma 4 (values at 1).** For d > 1, Φ_d(1) = p if d is a power of the prime p, and Φ_d(1) = 1
otherwise. Also ∏_{d | L, d ≠ 1} Φ_d = 1 + X + … + X^{L−1}, so ∏_{d | L, d ≠ 1} Φ_d(1) = L.

**Proof of the statement.** Let D be the set of divisors d ≠ 1 of L. Split D into
T_A = {d : Φ_d | P_A} and T_B = {d : Φ_d ∤ P_A}, and put S = {s ∈ T_B : s is a prime power}.
S depends only on A.

Fix B ∈ ℬ. For d ∈ T_B take ζ = exp(2πi/d). Lemma 2 gives P_A(ζ) ≠ 0, Lemma 1 gives
P_A(ζ) P_B(ζ) = 0, so P_B(ζ) = 0 and Φ_d | P_B by Lemma 2 again. By Lemma 3,
∏_{T_A} Φ_d | P_A and ∏_{T_B} Φ_d | P_B. Evaluate at 1: α := ∏_{T_A} Φ_d(1) divides |A| and
β := ∏_{T_B} Φ_d(1) divides |B|. By Lemma 4, α, β > 0 and αβ = L. The tiling bijection gives
|A| |B| = L. Writing |A| = αu and |B| = βv yields uv = 1, and v = −1 is impossible because
|B| ≥ 0 < β. Hence |B| = β, and by Lemma 4 β = ∏_{s ∈ S} minFac(s). This is (2); (1) is
immediate from the definition of S.

For (3), let k have additive order s ∈ S. The character χ is faithful: χ(y) = 1 forces
L | val y, so y = 0. Hence χ(k)^m = χ(m·k) = 1 exactly when s | m, that is, χ(k) is a primitive
s-th root of unity. Since Φ_s | P_B, Lemma 2 gives P_B(χ(k)) = 0, and
P_B(χ(k)) = ∑_{b ∈ B} χ(k)^{val b} = ∑_{b ∈ B} χ(k b).

## What is original here and what is assembled

- Assembled from Mathlib: irreducibility of cyclotomic polynomials over ℤ and their coprimality
  over ℚ, Φ_{p^k}(1) = p, Φ_n(1) = 1 for n not a prime power, the factorization of the geometric
  sum, and basic facts on `AddChar` and `ZMod`.
- Written for this file: the mask polynomial, Lemma 1 for `ZMod L`, the descent in Lemma 3,
  the counting argument with T_A and T_B, and the identification of χ(k) as a primitive root.
- The counting argument is a small variation on Coven–Meyerowitz Lemma 2.1: it uses all
  divisors d ≠ 1 of L instead of only prime powers, which avoids a separate proof that the
  prime-power divisors of L contribute exactly L.

## Limitations

- This is a formalization of a published theorem, not new mathematics.
- Only (T1) is covered. Condition (T2), the sibling hypothesis `H2`, and the open conjecture are
  untouched.
- The check was run locally with `tools/oma.sh check`; the upstream CI has not run on it yet.

## References

1. E. M. Coven, A. Meyerowitz, *Tiling the integers with translates of one finite set*,
   J. Algebra 212 (1999), 161–174.
2. B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic
   problem*, J. Funct. Anal. 16 (1974), 101–121.
3. I. Łaba, *The spectral set conjecture and multiplicative properties of roots of polynomials*,
   J. London Math. Soc. 65 (2002), 661–671.
