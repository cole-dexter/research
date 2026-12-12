import Mathlib

/-!
# Explicit algebraic expressions for the Rogers–Ramanujan pair

Source https://mathoverflow.net/questions/181861 by Paramanand Singh
Credit @cole-dexter and GPT-6 via Codex

With q = exp(π i τ) we use the eta product for the elliptic modulus
k = θ₂(τ)²/θ₃(τ)². The invariant J(k) is j(τ/2), by duplication.
The modular pair A, B has weight zero, so the K factor is one.

The two hypotheses are the classical continued fraction identities
from W. Duke, Continued Fractions and Modular Functions, equations
(2.5), (4.1), (7.7), or J. M. Campbell, arXiv 2402.02546, (3), (12).
We ask for explicit algebraic equations over k for the normalized
functions, a uniform bound on the number of values, and the obstruction
to using a weight-zero algebraic expression for either raw function.
Branches at the cusp have t ~ q⁻¹, r ~ q^(1/5), a ~ q^(-1/60).
-/

namespace OMA.S_mo_181861

noncomputable section

def P (q : ℂ) (a : ℕ) : ℂ := ∏' n : ℕ, (1 - q ^ (5 * n + a))

def euler (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
def q (τ : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * τ)
def u (τ : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * τ / 60)
def G (τ : ℂ) : ℂ := (P (q τ) 1 * P (q τ) 4)⁻¹
def H (τ : ℂ) : ℂ := (P (q τ) 2 * P (q τ) 3)⁻¹
def A (τ : ℂ) : ℂ := G τ / u τ
def B (τ : ℂ) : ℂ := u τ ^ 11 * H τ
def R (τ : ℂ) : ℂ := u τ ^ 12 * H τ / G τ
def T (τ : ℂ) : ℂ := (euler (q τ) / euler (q τ ^ 5))^6 / q τ
open ModularForm
def k (τ : ℂ) : ℂ := 4 * eta (τ/2)^4 * eta (2*τ)^8 / eta τ^12
def J (x : ℂ) : ℂ := 16 * (1 + 14*x^2 + x^4)^3 / (x^2 * (1 - x^2)^4)

def equations (x t r a b : ℂ) : Prop :=
  (t^2 + 250*t + 3125)^3 = J x * t^5 ∧
  r^10 + (t+11)*r^5 = 1 ∧ a^12 * (t*r^6) = 1 ∧ b = r*a

def atModulus (x : ℂ) : Set ℂ := {τ | 0 < τ.im ∧ k τ = x}

theorem main :
    (∀ τ : ℂ, 0 < τ.im → R τ ^ 5 * (T τ + 11 + R τ ^ 5) = 1) →
    (∀ τ : ℂ, 0 < τ.im →
      J (k τ) * (R τ ^ 5 * (1 - 11*R τ^5 - R τ^10)^5) =
      (1 + 228*R τ^5 + 494*R τ^10 - 228*R τ^15 + R τ^20)^3) →
    (∀ τ : ℂ, 0 < τ.im → equations (k τ) (T τ) (R τ) (A τ) (B τ)) ∧
    (∀ x : ℂ, ∃ s : Finset (ℂ × ℂ), s.card ≤ 720 ∧
      ∀ t r a b : ℂ, equations x t r a b → (a,b) ∈ s) ∧
    ∀ τ : ℂ, 0 < τ.im →
      (G '' atModulus (k τ)).Infinite ∧ (H '' atModulus (k τ)).Infinite := by
  sorry

end
end OMA.S_mo_181861
