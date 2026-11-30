import Mathlib

/-!
# Exponential-polynomial sequences (helper library for OEIS A277410)

Sequences `u : ℕ → ℚ` are handled through their exponential generating functions
`egf u = Σ u n X^n / n!` in `PowerSeries ℚ`. Under `egf`, binomial convolution is the product
and the shift `n ↦ u (n+1)` is the formal derivative.

The class `EPs w` is the `ℚ`-span of `1` and of the series `E a * X^m` with `a ≥ 1`,
`m + 2 a ≤ w`, where `E a = exp(a x)`. A sequence is `EP w` if its e.g.f. lies in `EPs w`.
In coefficient form `E a * X^m` is the sequence `n ↦ n.descFactorial m * a^(n-m)`, so `EP w`
sequences are exactly `c * [n = 0] + Σ_a a^n q_a(n)` with `deg q_a + 2a ≤ w`
(see `mem_EPs_iff` for the explicit representation).
-/

noncomputable section

open PowerSeries

namespace OMA.A277410EP

/-! ## Sequences and their e.g.f. -/

/-- Binomial convolution, the coefficient form of the product of e.g.f.s. -/
def conv (u v : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * u i * v (n - i)

/-- The shift `n ↦ u (n+1)`, the coefficient form of the derivative of the e.g.f. -/
def shift (u : ℕ → ℚ) (n : ℕ) : ℚ := u (n + 1)

/-- The exponential generating function of a sequence. -/
def egf (u : ℕ → ℚ) : PowerSeries ℚ := PowerSeries.mk fun n => u n / (n.factorial : ℚ)

/-- The coefficient sequence of an e.g.f. -/
def seqOf (F : PowerSeries ℚ) (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n F

@[simp] lemma coeff_egf (u : ℕ → ℚ) (n : ℕ) : coeff n (egf u) = u n / (n.factorial : ℚ) := by
  simp [egf]

lemma seqOf_egf (u : ℕ → ℚ) : seqOf (egf u) = u := by
  funext n
  have h : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp [seqOf, coeff_egf]
  field_simp

lemma egf_seqOf (F : PowerSeries ℚ) : egf (seqOf F) = F := by
  ext n
  have h : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp [seqOf, coeff_egf]
  field_simp

lemma egf_injective : Function.Injective egf := by
  intro u v h
  rw [← seqOf_egf u, ← seqOf_egf v, h]

lemma egf_add (u v : ℕ → ℚ) : egf (u + v) = egf u + egf v := by
  ext n; simp [add_div]

lemma egf_smul (c : ℚ) (u : ℕ → ℚ) : egf (c • u) = c • egf u := by
  ext n; simp [mul_div_assoc]

lemma egf_zero : egf 0 = 0 := by ext n; simp

lemma egf_conv (u v : ℕ → ℚ) : egf (conv u v) = egf u * egf v := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_egf, conv,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [coeff_egf]
  have h1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℚ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Nat.cast_choose ℚ hin]
  field_simp

lemma egf_shift (u : ℕ → ℚ) : egf (shift u) = d⁄dX ℚ (egf u) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf, shift, Nat.factorial_succ]
  have h1 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

/-! ## The exponentials `E a = exp(a x)` -/

/-- `E a = exp(a x)` as a formal power series over `ℚ`. -/
def E (a : ℕ) : PowerSeries ℚ := rescale (a : ℚ) (exp ℚ)

lemma coeff_E (a n : ℕ) : coeff n (E a) = (a : ℚ) ^ n / (n.factorial : ℚ) := by
  simp [E, coeff_exp, div_eq_mul_inv]

lemma E_mul_E (a b : ℕ) : E a * E b = E (a + b) := by
  rw [E, E, E, exp_mul_exp_eq_exp_add]; push_cast; rfl

lemma E_zero : E 0 = 1 := by
  ext n; rw [coeff_E]; rcases n with _ | n <;> simp

lemma derivative_E (a : ℕ) : d⁄dX ℚ (E a) = (a : ℚ) • E a := by
  ext n
  rw [coeff_derivative, coeff_E, coeff_smul, coeff_E, Nat.factorial_succ, pow_succ, smul_eq_mul]
  have h1 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

lemma derivative_X_pow (m : ℕ) :
    d⁄dX ℚ ((X : PowerSeries ℚ) ^ m) = (m : ℚ) • (X : PowerSeries ℚ) ^ (m - 1) := by
  rw [Derivation.leibniz_pow, derivative_X, smul_eq_mul, mul_one, nsmul_eq_mul]
  rw [Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul]

/-- The sequence of `E a * X^m` is `n ↦ n.descFactorial m * a^(n-m)`. -/
lemma seqOf_E_mul_X_pow (a m n : ℕ) :
    seqOf (E a * X ^ m) n = (n.descFactorial m : ℚ) * (a : ℚ) ^ (n - m) := by
  rw [seqOf, coeff_mul_X_pow']
  split_ifs with h
  · rw [coeff_E]
    have h1 : ((n - m).factorial : ℚ) ≠ 0 := by exact_mod_cast (n - m).factorial_ne_zero
    rw [Nat.descFactorial_eq_div h]
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (Nat.sub_le n m)) h1]
    field_simp
  · push Not at h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

/-! ## The class `EPs w` -/

/-- Generators of weight at most `w`: `1`, and `E a * X^m` with `a ≥ 1`, `m + 2a ≤ w`. -/
def gens (w : ℕ) : Set (PowerSeries ℚ) :=
  {1} ∪ {f | ∃ a m : ℕ, 1 ≤ a ∧ m + 2 * a ≤ w ∧ f = E a * X ^ m}

/-- Exponential-polynomial e.g.f.s of weight at most `w`. -/
def EPs (w : ℕ) : Submodule ℚ (PowerSeries ℚ) := Submodule.span ℚ (gens w)

/-- A sequence is exponential-polynomial of weight at most `w`. -/
def EP (w : ℕ) (u : ℕ → ℚ) : Prop := egf u ∈ EPs w

lemma gens_mono {w w' : ℕ} (h : w ≤ w') : gens w ⊆ gens w' := by
  rintro f (hf | ⟨a, m, ha, hw, rfl⟩)
  · exact Or.inl hf
  · exact Or.inr ⟨a, m, ha, hw.trans h, rfl⟩

lemma EPs_mono {w w' : ℕ} (h : w ≤ w') : EPs w ≤ EPs w' := Submodule.span_mono (gens_mono h)

lemma one_mem_EPs (w : ℕ) : (1 : PowerSeries ℚ) ∈ EPs w :=
  Submodule.subset_span (Or.inl rfl)

lemma C_mem_EPs (w : ℕ) (c : ℚ) : PowerSeries.C c ∈ EPs w := by
  have : PowerSeries.C c = c • (1 : PowerSeries ℚ) := by
    rw [smul_eq_C_mul, mul_one]
  rw [this]; exact Submodule.smul_mem _ c (one_mem_EPs w)

lemma E_mul_X_pow_mem {w a m : ℕ} (ha : 1 ≤ a) (hw : m + 2 * a ≤ w) :
    E a * X ^ m ∈ EPs w :=
  Submodule.subset_span (Or.inr ⟨a, m, ha, hw, rfl⟩)

lemma gens_mul {w₁ w₂ : ℕ} {f g : PowerSeries ℚ} (hf : f ∈ gens w₁) (hg : g ∈ gens w₂) :
    f * g ∈ EPs (w₁ + w₂) := by
  rcases hf with hf | ⟨a, m, ha, hw, rfl⟩ <;> rcases hg with hg | ⟨b, l, hb, hw', rfl⟩
  · rw [Set.mem_singleton_iff.1 hf, Set.mem_singleton_iff.1 hg, mul_one]
    exact one_mem_EPs _
  · rw [Set.mem_singleton_iff.1 hf, one_mul]
    exact E_mul_X_pow_mem hb (by omega)
  · rw [Set.mem_singleton_iff.1 hg, mul_one]
    exact E_mul_X_pow_mem ha (by omega)
  · have : E a * X ^ m * (E b * X ^ l) = E (a + b) * X ^ (m + l) := by
      rw [← E_mul_E, pow_add]; ring
    rw [this]
    exact E_mul_X_pow_mem (by omega) (by omega)

/-- Closure under products (binomial convolution), with weights adding. -/
lemma EPs_mul {w₁ w₂ : ℕ} {F G : PowerSeries ℚ} (hF : F ∈ EPs w₁) (hG : G ∈ EPs w₂) :
    F * G ∈ EPs (w₁ + w₂) := by
  have h : F * G ∈ EPs w₁ * EPs w₂ := Submodule.mul_mem_mul hF hG
  rw [EPs, EPs, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact gens_mul hf hg

lemma deriv_gens {w : ℕ} {f : PowerSeries ℚ} (hf : f ∈ gens w) : d⁄dX ℚ f ∈ EPs w := by
  rcases hf with hf | ⟨a, m, ha, hw, rfl⟩
  · rw [Set.mem_singleton_iff.1 hf, derivative_one]; exact zero_mem _
  · rw [Derivation.leibniz, derivative_E, derivative_X_pow, smul_eq_mul, smul_eq_mul]
    have e1 : E a * ((m : ℚ) • X ^ (m - 1)) = (m : ℚ) • (E a * X ^ (m - 1)) := by
      rw [mul_smul_comm]
    have e2 : (X : PowerSeries ℚ) ^ m * ((a : ℚ) • E a) = (a : ℚ) • (E a * X ^ m) := by
      rw [mul_smul_comm, mul_comm]
    rw [e1, e2]
    exact add_mem (Submodule.smul_mem _ _ (E_mul_X_pow_mem ha (by omega)))
      (Submodule.smul_mem _ _ (E_mul_X_pow_mem ha hw))

/-- Closure under the derivative (the shift), weight kept. -/
lemma EPs_deriv {w : ℕ} {F : PowerSeries ℚ} (hF : F ∈ EPs w) : d⁄dX ℚ F ∈ EPs w := by
  induction hF using Submodule.span_induction with
  | mem f hf => exact deriv_gens hf
  | zero => rw [map_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | smul c f _ hf => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hf

/-! ### Sequence-level closure -/

lemma EP_zero (w : ℕ) : EP w 0 := by rw [EP, egf_zero]; exact zero_mem _

lemma EP_add {w : ℕ} {u v : ℕ → ℚ} (hu : EP w u) (hv : EP w v) : EP w (u + v) := by
  rw [EP, egf_add]; exact add_mem hu hv

lemma EP_smul {w : ℕ} (c : ℚ) {u : ℕ → ℚ} (hu : EP w u) : EP w (c • u) := by
  rw [EP, egf_smul]; exact Submodule.smul_mem _ c hu

lemma EP_mono {w w' : ℕ} (h : w ≤ w') {u : ℕ → ℚ} (hu : EP w u) : EP w' u := EPs_mono h hu

lemma EP_conv {w₁ w₂ : ℕ} {u v : ℕ → ℚ} (hu : EP w₁ u) (hv : EP w₂ v) :
    EP (w₁ + w₂) (conv u v) := by
  rw [EP, egf_conv]; exact EPs_mul hu hv

lemma EP_shift {w : ℕ} {u : ℕ → ℚ} (hu : EP w u) : EP w (shift u) := by
  rw [EP, egf_shift]; exact EPs_deriv hu

/-! ## The ODE `V' = V + R'` with resonance at `a = 1` -/

lemma derivative_E_mul_X_pow (a m : ℕ) :
    d⁄dX ℚ (E a * X ^ m) = (a : ℚ) • (E a * X ^ m) + (m : ℚ) • (E a * X ^ (m - 1)) := by
  rw [Derivation.leibniz, derivative_E, derivative_X_pow, smul_eq_mul, smul_eq_mul,
    mul_smul_comm, mul_smul_comm, add_comm, mul_comm ((X : PowerSeries ℚ) ^ m)]

/-- Generators for the right-hand side: the `a = 1` part has weight at most `w - 1`. -/
def gens1 (w : ℕ) : Set (PowerSeries ℚ) :=
  {1} ∪ {f | ∃ a m : ℕ, 2 ≤ a ∧ m + 2 * a ≤ w ∧ f = E a * X ^ m} ∪
    {f | ∃ m : ℕ, m + 3 ≤ w ∧ f = E 1 * X ^ m}

/-- Right-hand sides of weight `w` whose `a = 1` part has weight at most `w - 1`. -/
def EPs1 (w : ℕ) : Submodule ℚ (PowerSeries ℚ) := Submodule.span ℚ (gens1 w)

lemma EPs1_le (w : ℕ) : EPs1 w ≤ EPs w := by
  refine Submodule.span_le.2 ?_
  rintro f ((hf | ⟨a, m, ha, hw, rfl⟩) | ⟨m, hw, rfl⟩)
  · rw [Set.mem_singleton_iff.1 hf]; exact one_mem_EPs w
  · exact E_mul_X_pow_mem (by omega) hw
  · exact E_mul_X_pow_mem le_rfl (by omega)

/-- Everything of weight `w - 1` qualifies as a right-hand side for weight `w`. -/
lemma EPs_pred_le (w : ℕ) : EPs (w - 1) ≤ EPs1 w := by
  refine Submodule.span_le.2 ?_
  rintro f (hf | ⟨a, m, ha, hw, rfl⟩)
  · exact Submodule.subset_span (Or.inl (Or.inl hf))
  · rcases Nat.lt_or_ge a 2 with h | h
    · obtain rfl : a = 1 := by omega
      exact Submodule.subset_span (Or.inr ⟨m, by omega, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨a, m, h, by omega, rfl⟩))

/-- Non-resonant case: `V' - V = E a * X^m` is solvable with the same frequency and degree. -/
lemma solve_nonres {a : ℕ} (ha : 2 ≤ a) (m : ℕ) :
    ∃ V : PowerSeries ℚ, (∀ w, m + 2 * a ≤ w → V ∈ EPs w) ∧
      d⁄dX ℚ V - V = E a * X ^ m := by
  have ha' : ((a : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  induction m with
  | zero =>
    refine ⟨((a : ℚ) - 1)⁻¹ • (E a * X ^ 0), fun w hw => ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (E_mul_X_pow_mem (by omega) hw)
    · rw [Derivation.map_smul, derivative_E_mul_X_pow]
      simp only [Nat.cast_zero, zero_smul, add_zero]
      match_scalars
      field_simp
  | succ m ih =>
    obtain ⟨V, hV, hV'⟩ := ih
    refine ⟨((a : ℚ) - 1)⁻¹ • (E a * X ^ (m + 1) - ((m : ℚ) + 1) • V), fun w hw => ?_, ?_⟩
    · refine Submodule.smul_mem _ _ (sub_mem (E_mul_X_pow_mem (by omega) hw)
        (Submodule.smul_mem _ _ (hV w (by omega))))
    · have hd : d⁄dX ℚ V = V + E a * X ^ m := by rw [← hV']; abel
      rw [Derivation.map_smul, map_sub, Derivation.map_smul, derivative_E_mul_X_pow, hd,
        Nat.add_sub_cancel]
      push_cast
      rw [← smul_sub]
      have key : (a : ℚ) • (E a * X ^ (m + 1)) + ((m : ℚ) + 1) • (E a * X ^ m) -
          ((m : ℚ) + 1) • (V + E a * X ^ m) - (E a * X ^ (m + 1) - ((m : ℚ) + 1) • V) =
          ((a : ℚ) - 1) • (E a * X ^ (m + 1)) := by
        rw [sub_smul, one_smul, smul_add]; abel
      rw [key, smul_smul, inv_mul_cancel₀ ha', one_smul]

lemma constantCoeff_E (a : ℕ) : constantCoeff (E a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_E]; simp

/-- The power-series ODE: for a right-hand side `R` with resonant part of weight `≤ w - 1`,
`V' = V + R'` has a solution of weight `w` with `V(0) = 0`. -/
lemma solve_ode {w : ℕ} {R : PowerSeries ℚ} (hR : R ∈ EPs1 w) :
    ∃ V ∈ EPs w, d⁄dX ℚ V = V + d⁄dX ℚ R ∧ constantCoeff V = 0 := by
  -- normalising the constant coefficient with a multiple of `E 1`
  have fix : ∀ (g V₀ : PowerSeries ℚ), 2 ≤ w → V₀ ∈ EPs w → d⁄dX ℚ V₀ - V₀ = d⁄dX ℚ g →
      ∃ V ∈ EPs w, d⁄dX ℚ V = V + d⁄dX ℚ g ∧ constantCoeff V = 0 := by
    intro g V₀ hw hV₀ hV₀'
    refine ⟨V₀ - constantCoeff V₀ • E 1, sub_mem hV₀ (Submodule.smul_mem _ _ ?_), ?_, ?_⟩
    · have := E_mul_X_pow_mem (w := w) (a := 1) (m := 0) le_rfl (by omega)
      simpa using this
    · rw [map_sub, Derivation.map_smul, derivative_E, Nat.cast_one, one_smul, ← hV₀']; abel
    · rw [map_sub, smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_E, mul_one, sub_self]
  induction hR using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨a, m, ha, hw, rfl⟩) | ⟨m, hw, rfl⟩
    · refine ⟨0, zero_mem _, ?_, by simp⟩
      rw [Set.mem_singleton_iff.1 hg, derivative_one]; simp
    · obtain ⟨V₁, hV₁, hV₁'⟩ := solve_nonres ha m
      obtain ⟨V₂, hV₂, hV₂'⟩ := solve_nonres ha (m - 1)
      refine fix _ ((a : ℚ) • V₁ + (m : ℚ) • V₂) (by omega)
        (add_mem (Submodule.smul_mem _ _ (hV₁ w hw))
          (Submodule.smul_mem _ _ (hV₂ w (by omega)))) ?_
      rw [map_add, Derivation.map_smul, Derivation.map_smul, derivative_E_mul_X_pow,
        ← hV₁', ← hV₂', smul_sub, smul_sub]
      abel
    · refine fix _ (((m : ℚ) + 1)⁻¹ • (E 1 * X ^ (m + 1)) + E 1 * X ^ m) (by omega)
        (add_mem (Submodule.smul_mem _ _ (E_mul_X_pow_mem le_rfl (by omega)))
          (E_mul_X_pow_mem le_rfl (by omega))) ?_
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      rw [map_add, Derivation.map_smul, derivative_E_mul_X_pow, derivative_E_mul_X_pow,
        Nat.add_sub_cancel]
      push_cast
      match_scalars <;> field_simp <;> ring
  | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨V, hV, hV', hV0⟩ := hf
    obtain ⟨W, hW, hW', hW0⟩ := hg
    refine ⟨V + W, add_mem hV hW, ?_, by rw [map_add, hV0, hW0, add_zero]⟩
    rw [map_add, map_add, hV', hW']; abel
  | smul c f _ hf =>
    obtain ⟨V, hV, hV', hV0⟩ := hf
    refine ⟨c • V, Submodule.smul_mem _ c hV, ?_,
      by rw [smul_eq_C_mul, map_mul, hV0, mul_zero]⟩
    rw [Derivation.map_smul, Derivation.map_smul, hV', smul_add]

lemma eq_zero_of_derivative_eq_self {W : PowerSeries ℚ} (h : d⁄dX ℚ W = W)
    (h0 : constantCoeff W = 0) : W = 0 := by
  ext n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have := congrArg (coeff n) h
    rw [coeff_derivative, ih] at this
    simp only [map_zero]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.1 this).resolve_right hn

/-- **ODE lemma (sequence form).** If `r` is exponential-polynomial of weight `w` with the
resonant (`a = 1`) part of weight at most `w - 1`, then the solution of `v (n+1) = v n + r (n+1)`,
`v 0 = 0` (the coefficient form of `A' = A + R'`, `A(0) = 0`) is exponential-polynomial of
weight `w`. -/
theorem EP_ode {w : ℕ} {r v : ℕ → ℚ} (hr : egf r ∈ EPs1 w) (h0 : v 0 = 0)
    (hv : ∀ n, v (n + 1) = v n + r (n + 1)) : EP w v := by
  obtain ⟨V, hV, hV', hV0⟩ := solve_ode hr
  have hsv : shift v = v + shift r := by funext n; simp [shift, hv]
  have hd : d⁄dX ℚ (egf v) = egf v + d⁄dX ℚ (egf r) := by
    rw [← egf_shift, hsv, egf_add, egf_shift]
  have hW : egf v - V = 0 := by
    apply eq_zero_of_derivative_eq_self
    · rw [map_sub, hd, hV']; abel
    · rw [map_sub, hV0, sub_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_egf, h0, zero_div]
  rw [EP, sub_eq_zero.1 hW]; exact hV

/-! ## The constant-part projection -/

/-- The purely exponential part: the span of `E a * X^m` with `a ≥ 1` (any degree). -/
def Xpart : Submodule ℚ (PowerSeries ℚ) :=
  Submodule.span ℚ {f | ∃ a m : ℕ, 1 ≤ a ∧ f = E a * X ^ m}

/-- Elements of `Xpart` are finite sums `Σ_{a ∈ S} E a * P a` with polynomials `P a`. -/
lemma Xpart_rep {x : PowerSeries ℚ} (hx : x ∈ Xpart) :
    ∃ (S : Finset ℕ) (P : ℕ → Polynomial ℚ), (∀ a ∈ S, 1 ≤ a) ∧
      x = ∑ a ∈ S, E a * (P a : PowerSeries ℚ) := by
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, m, ha, rfl⟩ := hf
    refine ⟨{a}, fun _ => Polynomial.X ^ m, by simpa using ha, ?_⟩
    simp [Polynomial.coe_pow, Polynomial.coe_X]
  | zero => exact ⟨∅, fun _ => 0, by simp, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨S₁, P₁, h₁, rfl⟩ := hf
    obtain ⟨S₂, P₂, h₂, rfl⟩ := hg
    refine ⟨S₁ ∪ S₂, fun a => (if a ∈ S₁ then P₁ a else 0) + (if a ∈ S₂ then P₂ a else 0),
      fun a ha => ?_, ?_⟩
    · rcases Finset.mem_union.1 ha with h | h
      · exact h₁ a h
      · exact h₂ a h
    · have e : ∀ (T : Finset ℕ) (Q : ℕ → Polynomial ℚ) (a : ℕ),
          E a * ((if a ∈ T then Q a else 0 : Polynomial ℚ) : PowerSeries ℚ) =
            if a ∈ T then E a * (Q a : PowerSeries ℚ) else 0 := by
        intro T Q a; split_ifs <;> simp
      simp only [Polynomial.coe_add, mul_add, Finset.sum_add_distrib, e, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  | smul c f _ hf =>
    obtain ⟨S, P, h, rfl⟩ := hf
    refine ⟨S, fun a => Polynomial.C c * P a, h, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.coe_mul, Polynomial.coe_C, smul_eq_C_mul]; ring

/-- The degree measure used in the independence argument. -/
def measure (S : Finset ℕ) (P : ℕ → Polynomial ℚ) : ℕ :=
  ∑ a ∈ S, if P a = 0 then 0 else (P a).natDegree + 1

/-- **Independence.** A purely exponential sum `Σ_{a ∈ S} E a * P a` (all `a ≥ 1`) that is a
constant must be the zero constant. -/
lemma const_eq_zero_of_sum (N : ℕ) : ∀ (S : Finset ℕ) (P : ℕ → Polynomial ℚ) (c : ℚ),
    measure S P ≤ N → (∀ a ∈ S, 1 ≤ a) →
    ∑ a ∈ S, E a * (P a : PowerSeries ℚ) = PowerSeries.C c → c = 0 := by
  induction N with
  | zero =>
    intro S P c hN hS h
    have hP : ∀ a ∈ S, P a = 0 := by
      intro a ha
      by_contra hne
      have : (if P a = 0 then 0 else (P a).natDegree + 1) ≤ measure S P :=
        Finset.single_le_sum (f := fun a => if P a = 0 then 0 else (P a).natDegree + 1)
          (fun _ _ => Nat.zero_le _) ha
      rw [if_neg hne] at this; omega
    rw [Finset.sum_eq_zero (fun a ha => by rw [hP a ha, Polynomial.coe_zero, mul_zero])] at h
    have := congrArg constantCoeff h
    simpa using this.symm
  | succ N ih =>
    intro S P c hN hS h
    by_cases hall : ∀ a ∈ S, P a = 0
    · exact ih S P c (by
        rw [measure, Finset.sum_eq_zero (fun a ha => by rw [if_pos (hall a ha)])]; omega) hS h
    push Not at hall
    obtain ⟨a₀, ha₀, hP₀⟩ := hall
    -- apply `d - a₀`
    set Q : ℕ → Polynomial ℚ := fun a =>
      Polynomial.C ((a : ℚ) - a₀) * P a + Polynomial.derivative (P a) with hQ
    have key : ∀ a, d⁄dX ℚ (E a * (P a : PowerSeries ℚ)) - (a₀ : ℚ) • (E a * (P a : PowerSeries ℚ))
        = E a * (Q a : PowerSeries ℚ) := by
      intro a
      rw [Derivation.leibniz, derivative_E, derivative_coe, hQ]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, map_sub, Polynomial.coe_sub,
        Polynomial.coe_C, smul_eq_mul, smul_eq_C_mul]
      ring
    have h2 : ∑ a ∈ S, E a * (Q a : PowerSeries ℚ) = PowerSeries.C (-(a₀ : ℚ) * c) := by
      have := congrArg (fun F => d⁄dX ℚ F - (a₀ : ℚ) • F) h
      simp only [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, key] at this
      rw [this, derivative_C, zero_sub, smul_eq_C_mul, ← map_mul, ← map_neg]
      ring_nf
    have hlt : measure S Q < measure S P := by
      apply Finset.sum_lt_sum
      · intro a _
        by_cases hPa : P a = 0
        · simp [hQ, hPa]
        · rw [if_neg hPa]
          split_ifs with hQa
          · exact Nat.zero_le _
          · have : (Q a).natDegree ≤ (P a).natDegree :=
              (Polynomial.natDegree_add_le _ _).trans (max_le
                (Polynomial.natDegree_C_mul_le _ _)
                ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)))
            omega
      · refine ⟨a₀, ha₀, ?_⟩
        rw [if_neg hP₀]
        have hQ₀ : Q a₀ = Polynomial.derivative (P a₀) := by simp [hQ]
        split_ifs with hQa
        · exact Nat.succ_pos _
        · rw [hQ₀] at hQa ⊢
          have hd : (P a₀).natDegree ≠ 0 := by
            intro h0
            exact hQa (Polynomial.derivative_of_natDegree_zero h0)
          have := Polynomial.natDegree_derivative_lt hd
          omega
    have := ih S Q (-(a₀ : ℚ) * c) (by omega) hS h2
    have ha : (a₀ : ℚ) ≠ 0 := by exact_mod_cast (show a₀ ≠ 0 by have := hS a₀ ha₀; omega)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (neg_eq_zero.1 h') ha
    · exact h'

lemma C_mem_Xpart {c : ℚ} (h : PowerSeries.C c ∈ Xpart) : c = 0 := by
  obtain ⟨S, P, hS, hx⟩ := Xpart_rep h
  exact const_eq_zero_of_sum _ S P c le_rfl hS hx.symm

lemma gens_decomp {w : ℕ} {F : PowerSeries ℚ} (hF : F ∈ EPs w) :
    ∃ c : ℚ, F - PowerSeries.C c ∈ Xpart := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with hf | ⟨a, m, ha, _, rfl⟩
    · exact ⟨1, by rw [Set.mem_singleton_iff.1 hf, map_one, sub_self]; exact zero_mem _⟩
    · exact ⟨0, by rw [map_zero, sub_zero]; exact Submodule.subset_span ⟨a, m, ha, rfl⟩⟩
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    exact ⟨c + d, by rw [map_add]; convert add_mem hc hd using 1; abel⟩
  | smul r f _ hf =>
    obtain ⟨c, hc⟩ := hf
    refine ⟨r * c, ?_⟩
    have : r • f - PowerSeries.C (r * c) = r • (f - PowerSeries.C c) := by
      rw [smul_sub, map_mul, smul_eq_C_mul, smul_eq_C_mul]
    rw [this]; exact Submodule.smul_mem _ r hc

lemma Xpart_mul {x y : PowerSeries ℚ} (hx : x ∈ Xpart) (hy : y ∈ Xpart) : x * y ∈ Xpart := by
  have h : x * y ∈ Xpart * Xpart := Submodule.mul_mem_mul hx hy
  rw [Xpart, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨f, ⟨a, m, ha, rfl⟩, g, ⟨b, l, hb, rfl⟩, rfl⟩
  show E a * X ^ m * (E b * X ^ l) ∈ Xpart
  have : E a * X ^ m * (E b * X ^ l) = E (a + b) * X ^ (m + l) := by
    rw [← E_mul_E, pow_add]; ring
  rw [this]; exact Submodule.subset_span ⟨a + b, m + l, by omega, rfl⟩

lemma Xpart_deriv {x : PowerSeries ℚ} (hx : x ∈ Xpart) : d⁄dX ℚ x ∈ Xpart := by
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, m, ha, rfl⟩ := hf
    rw [derivative_E_mul_X_pow]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, m, ha, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, m - 1, ha, rfl⟩))
  | zero => rw [map_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | smul c f _ hf => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hf

open Classical in
/-- The constant part `π F`: the unique `c` with `F - c ∈ Xpart` (zero if there is none). -/
def constPart (F : PowerSeries ℚ) : ℚ :=
  if h : ∃ c : ℚ, F - PowerSeries.C c ∈ Xpart then h.choose else 0

lemma constPart_eq {F : PowerSeries ℚ} {c : ℚ} (h : F - PowerSeries.C c ∈ Xpart) :
    constPart F = c := by
  have hex : ∃ c : ℚ, F - PowerSeries.C c ∈ Xpart := ⟨c, h⟩
  rw [constPart, dif_pos hex]
  have h2 := hex.choose_spec
  have : PowerSeries.C (c - hex.choose) ∈ Xpart := by
    have := sub_mem h2 h
    rw [map_sub]; convert this using 1; abel
  exact (sub_eq_zero.1 (C_mem_Xpart this)).symm

lemma constPart_add {w₁ w₂ : ℕ} {F G : PowerSeries ℚ} (hF : F ∈ EPs w₁) (hG : G ∈ EPs w₂) :
    constPart (F + G) = constPart F + constPart G := by
  obtain ⟨c, hc⟩ := gens_decomp hF
  obtain ⟨d, hd⟩ := gens_decomp hG
  rw [constPart_eq hc, constPart_eq hd, constPart_eq (c := c + d)]
  rw [map_add]; convert add_mem hc hd using 1; abel

lemma constPart_smul {w : ℕ} (r : ℚ) {F : PowerSeries ℚ} (hF : F ∈ EPs w) :
    constPart (r • F) = r * constPart F := by
  obtain ⟨c, hc⟩ := gens_decomp hF
  rw [constPart_eq hc, constPart_eq (c := r * c)]
  have : r • F - PowerSeries.C (r * c) = r • (F - PowerSeries.C c) := by
    rw [smul_sub, map_mul, smul_eq_C_mul, smul_eq_C_mul]
  rw [this]; exact Submodule.smul_mem _ r hc

/-- `π` is multiplicative on the class (the e.g.f. product, i.e. binomial convolution). -/
lemma constPart_mul {w₁ w₂ : ℕ} {F G : PowerSeries ℚ} (hF : F ∈ EPs w₁) (hG : G ∈ EPs w₂) :
    constPart (F * G) = constPart F * constPart G := by
  obtain ⟨c, hc⟩ := gens_decomp hF
  obtain ⟨d, hd⟩ := gens_decomp hG
  rw [constPart_eq hc, constPart_eq hd, constPart_eq (c := c * d)]
  set x := F - PowerSeries.C c
  set y := G - PowerSeries.C d
  have hFx : F = x + PowerSeries.C c := by simp [x]
  have hGy : G = y + PowerSeries.C d := by simp [y]
  have : F * G - PowerSeries.C (c * d) = x * y + c • y + d • x := by
    rw [hFx, hGy, map_mul, smul_eq_C_mul, smul_eq_C_mul]; ring
  rw [this]
  exact add_mem (add_mem (Xpart_mul hc hd) (Submodule.smul_mem _ _ hd))
    (Submodule.smul_mem _ _ hc)

lemma constPart_one : constPart 1 = 1 := constPart_eq (by rw [map_one, sub_self]; exact zero_mem _)

/-- `π` kills derivatives (it commutes with the shift, which kills constants). -/
lemma constPart_deriv {w : ℕ} {F : PowerSeries ℚ} (hF : F ∈ EPs w) :
    constPart (d⁄dX ℚ F) = 0 := by
  obtain ⟨c, hc⟩ := gens_decomp hF
  refine constPart_eq ?_
  have : d⁄dX ℚ F - PowerSeries.C 0 = d⁄dX ℚ (F - PowerSeries.C c) := by
    rw [map_zero, sub_zero, map_sub, derivative_C, sub_zero]
  rw [this]; exact Xpart_deriv hc

/-! ### Sequence-level projection -/

/-- The constant part `π u` of a sequence: the `c` in `u n = c * [n = 0] + Σ_a a^n q_a(n)`. -/
def pi (u : ℕ → ℚ) : ℚ := constPart (egf u)

/-- The unit for `conv`: the sequence `[n = 0]` (its e.g.f. is `1`). -/
def delta (n : ℕ) : ℚ := if n = 0 then 1 else 0

lemma egf_delta : egf delta = 1 := by
  ext n; rcases n with _ | n <;> simp [delta, coeff_one]

lemma EP_delta (w : ℕ) : EP w delta := by rw [EP, egf_delta]; exact one_mem_EPs w

lemma pi_delta : pi delta = 1 := by rw [pi, egf_delta, constPart_one]

lemma pi_add {w₁ w₂ : ℕ} {u v : ℕ → ℚ} (hu : EP w₁ u) (hv : EP w₂ v) :
    pi (u + v) = pi u + pi v := by rw [pi, egf_add]; exact constPart_add hu hv

lemma pi_smul {w : ℕ} (r : ℚ) {u : ℕ → ℚ} (hu : EP w u) : pi (r • u) = r * pi u := by
  rw [pi, egf_smul]; exact constPart_smul r hu

lemma pi_conv {w₁ w₂ : ℕ} {u v : ℕ → ℚ} (hu : EP w₁ u) (hv : EP w₂ v) :
    pi (conv u v) = pi u * pi v := by rw [pi, egf_conv]; exact constPart_mul hu hv

lemma pi_shift {w : ℕ} {u : ℕ → ℚ} (hu : EP w u) : pi (shift u) = 0 := by
  rw [pi, egf_shift]; exact constPart_deriv hu

/-! ## Explicit representation -/

lemma E_mul_coe_mem {w a : ℕ} (ha : 1 ≤ a) (p : Polynomial ℚ) (hw : p.natDegree + 2 * a ≤ w) :
    E a * (p : PowerSeries ℚ) ∈ EPs w := by
  have hp : (p : PowerSeries ℚ) =
      ∑ i ∈ Finset.range (p.natDegree + 1), PowerSeries.C (p.coeff i) * X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [hp, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_left_comm, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (E_mul_X_pow_mem ha (by omega))

/-- The explicit form: `C c + Σ_{a ∈ S} E a * P a` with `a ≥ 1` and `deg P a + 2a ≤ w` lies in
`EPs w`; in coefficient form this is `u n = c * [n = 0] + Σ_a a^n q_a(n)`. -/
lemma mem_EPs_of_rep {w : ℕ} (c : ℚ) (S : Finset ℕ) (P : ℕ → Polynomial ℚ)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ (P a).natDegree + 2 * a ≤ w) :
    PowerSeries.C c + ∑ a ∈ S, E a * (P a : PowerSeries ℚ) ∈ EPs w :=
  add_mem (C_mem_EPs w c) (Submodule.sum_mem _ fun a ha => E_mul_coe_mem (hS a ha).1 _ (hS a ha).2)

/-- The constant part of an explicit representation is its constant `c`. -/
lemma constPart_rep (c : ℚ) (S : Finset ℕ) (P : ℕ → Polynomial ℚ) (hS : ∀ a ∈ S, 1 ≤ a) :
    constPart (PowerSeries.C c + ∑ a ∈ S, E a * (P a : PowerSeries ℚ)) = c := by
  refine constPart_eq ?_
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hp : (P a : PowerSeries ℚ) =
      ∑ i ∈ Finset.range ((P a).natDegree + 1), PowerSeries.C ((P a).coeff i) * X ^ i := by
    conv_lhs => rw [(P a).as_sum_range_C_mul_X_pow]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [hp, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_left_comm, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, i, hS a ha, rfl⟩)

end OMA.A277410EP
