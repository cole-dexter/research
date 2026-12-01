import Mathlib

/-!
# A weighted frame inequality for four opposite pairs of qutrit Weyl operators

The finite weighted estimate is stated for complex coefficients with arbitrary
phases. The opposite pairs need only have equal expectation magnitudes.
-/

namespace WernerBell

open Finset

/-- Weighted Cauchy–Schwarz for a finite sum of complex products. -/
theorem weighted_frame {ι : Type*} [Fintype ι]
    (h : ι → ℝ) (positive : ∀ i, 0 < h i) (c m : ι → ℂ) :
    ‖∑ i, c i * m i‖ ^ 2 ≤
      (∑ i, h i * ‖c i‖ ^ 2) * ∑ i, ‖m i‖ ^ 2 / h i := by
  classical
  let u (i : ι) := Real.sqrt (h i) * ‖c i‖
  let v (i : ι) := ‖m i‖ / Real.sqrt (h i)
  have uv (i : ι) : u i * v i = ‖c i * m i‖ := by
    dsimp [u, v]
    rw [norm_mul]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (positive i))]
  have uu (i : ι) : (u i)^2 = h i * ‖c i‖ ^ 2 := by
    simp [u, mul_pow, Real.sq_sqrt (positive i).le]
  have vv (i : ι) : (v i)^2 = ‖m i‖ ^ 2 / h i := by
    simp [v, div_pow, Real.sq_sqrt (positive i).le]
  have step : ‖∑ i, c i * m i‖ ≤ ∑ i, u i * v i := by
    simpa only [uv] using
      (norm_sum_le (Finset.univ : Finset ι) (fun i => c i * m i))
  calc
    _ ≤ (∑ i, u i * v i)^2 := by nlinarith [norm_nonneg (∑ i, c i * m i)]
    _ ≤ (∑ i, (u i)^2) * ∑ i, (v i)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ u v
    _ = _ := by simp only [uu, vv]

/-- Four opposite pairs with a normalized frame control the unique negative
coefficient. The quantitative factor is the frame-weighted average of the
reciprocal sums. -/
theorem bell_line_bound
    (h : Fin 4 × Fin 2 → ℝ) (c m : Fin 4 × Fin 2 → ℂ) (c₀ : ℂ)
    (positive : ∀ z, 0 < h z)
    (reciprocal : ∀ i, (h (i,0))⁻¹ + (h (i,1))⁻¹ ≤ 1)
    (opposite : ∀ i, ‖m (i,1)‖ = ‖m (i,0)‖)
    (normalized : ∑ i, ‖m (i,0)‖^2 = 1)
    (singular : c₀ = -∑ z, c z * m z) :
    ‖c₀‖^2 ≤ ∑ z, h z * ‖c z‖^2 := by
  have mass : (∑ z, ‖m z‖^2 / h z) ≤ 1 := by
    rw [← normalized, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    simp only [Fin.sum_univ_two, opposite, div_eq_mul_inv, ← mul_add]
    exact (mul_le_mul_of_nonneg_left (reciprocal i) (sq_nonneg _)).trans_eq (mul_one _)
  have energy : 0 ≤ ∑ z, h z * ‖c z‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (positive i).le (sq_nonneg _))
  rw [singular, norm_neg]
  exact (weighted_frame h positive c m).trans
    ((mul_le_mul_of_nonneg_left mass energy).trans_eq (mul_one _))

open ComplexConjugate

/-- A primitive third root used for the qutrit Weyl expectation coordinates. -/
noncomputable def omega : ℂ := ⟨-(1/2), Real.sqrt 3 / 2⟩

noncomputable def fft1 (x y z : ℂ) : ℂ := x + omega*y + conj omega*z
noncomputable def fft2 (x y z : ℂ) : ℂ := x + conj omega*y + omega*z

private theorem parseval_three (x y z : ℂ) :
    Complex.normSq (x+y+z) + Complex.normSq (fft1 x y z) + Complex.normSq (fft2 x y z)
    = 3*(Complex.normSq x + Complex.normSq y + Complex.normSq z) := by
  simp only [Complex.normSq_apply, fft1, fft2, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, omega]
  ring_nf
  norm_num
  ring

private theorem real_shift (x y z : ℝ) :
    Complex.normSq (fft1 x y z) = Complex.normSq (fft2 x y z) := by
  have h : conj (fft1 x y z) = fft2 x y z := by simp [fft1,fft2]
  rw [← h, Complex.normSq_conj]

/-- The four qutrit expectation representatives: Z, X, XZ and XZ²,
with X taking each computational label to its successor. -/
noncomputable def qutritFrame (x y z : ℂ) : Fin 4 → ℂ :=
  let a := conj y*x
  let b := conj z*y
  let c := conj x*z
  ![fft1 (Complex.normSq x) (Complex.normSq y) (Complex.normSq z),
    a+b+c, fft1 a b c, fft2 a b c]

/-- Pure-state Parseval, with arbitrary complex coordinates and no unit-vector
assumption. Each of the four opposite pairs contributes just one representative. -/
theorem qutrit_frame_parseval (x y z : ℂ) :
    ∑ i, ‖qutritFrame x y z i‖^2 = (‖x‖^2+‖y‖^2+‖z‖^2)^2 := by
  let a := Complex.normSq x
  let b := Complex.normSq y
  let c := Complex.normSq z
  have diag := parseval_three (a:ℂ) (b:ℂ) (c:ℂ)
  rw [← real_shift] at diag
  have sum_real : (a:ℂ)+(b:ℂ)+(c:ℂ) = ((a+b+c:ℝ):ℂ) := by push_cast; rfl
  rw [sum_real] at diag
  simp only [Complex.normSq_ofReal] at diag
  have off := parseval_three (conj y*x) (conj z*y) (conj x*z)
  simp only [Complex.normSq_mul, Complex.normSq_conj] at off
  simp only [Fin.sum_univ_four, Complex.sq_norm]
  change Complex.normSq (fft1 (a:ℂ) (b:ℂ) (c:ℂ)) +
    Complex.normSq (conj y*x + conj z*y + conj x*z) +
    Complex.normSq (fft1 (conj y*x) (conj z*y) (conj x*z)) +
    Complex.normSq (fft2 (conj y*x) (conj z*y) (conj x*z)) = _
  dsimp [a,b,c]
  dsimp [a,b,c] at diag
  linear_combination diag/2+off

/-- Z, X, XZ, XZ²; matrices act on column vectors, with X sending 0 to 1. -/
noncomputable def weylPositive (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1,0,0; 0,omega,0; 0,0,conj omega],
    !![0,0,1; 1,0,0; 0,1,0], !![0,0,conj omega; 1,0,0; 0,omega,0],
    !![0,0,omega; 1,0,0; 0,conj omega,0]] i

noncomputable def pairOperator (i : Fin 4 × Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  if i.2=0 then weylPositive i.1 else (weylPositive i.1).conjTranspose

noncomputable def bellCombination (c₀ : ℂ) (c : Fin 4 × Fin 2 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  c₀ • 1 + ∑ i, c i • pairOperator i

noncomputable def expectation (v : Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  dotProduct (star v) (M.mulVec v)

private theorem expAdjoint (v : Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    expectation v M.conjTranspose = conj (expectation v M) := by
  simp only [expectation, dotProduct, Matrix.mulVec, map_sum, Pi.star_apply, map_mul,
    Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem expFrame (v : Fin 3 → ℂ) (i : Fin 4) :
    expectation v (weylPositive i) = qutritFrame (v 0) (v 1) (v 2) i := by
  fin_cases i <;>
    simp [expectation, weylPositive, qutritFrame, Matrix.mulVec, Matrix.of_apply,
      dotProduct, Fin.sum_univ_three, fft1, fft2, ← Complex.mul_conj] <;> ring

private theorem expOne (v : Fin 3 → ℂ) :
    expectation v 1 = ((‖v 0‖^2+‖v 1‖^2+‖v 2‖^2 : ℝ):ℂ) := by
  simp [expectation, dotProduct, Fin.sum_univ_three, Complex.sq_norm, ← Complex.mul_conj,
    mul_comm]

private theorem expCombination (v : Fin 3 → ℂ) (c₀ : ℂ) (c : Fin 4 × Fin 2 → ℂ) :
    expectation v (bellCombination c₀ c) =
      c₀ * expectation v 1 + ∑ i, c i * expectation v (pairOperator i) := by
  simp only [expectation, bellCombination, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.sum_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- Any singular qutrit Weyl combination satisfies the four-line bound. -/
theorem bell_line_bound_of_det_zero
    (h : Fin 4 × Fin 2 → ℝ) (c : Fin 4 × Fin 2 → ℂ) (c₀ : ℂ)
    (positive : ∀ i, 0 < h i)
    (reciprocal : ∀ i, (h (i,0))⁻¹ + (h (i,1))⁻¹ ≤ 1)
    (singular : (bellCombination c₀ c).det=0) :
    ‖c₀‖^2 ≤ ∑ i, h i * ‖c i‖^2 := by
  classical
  obtain ⟨v, hv, null⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let s : ℝ := ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2
  have s_pos : 0 < s := by
    dsimp [s]
    by_contra! hzero
    apply hv
    funext i
    have vanish₀ : ‖v 0‖ = 0 := by nlinarith [sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖, norm_nonneg (v 0)]
    have vanish₁ : ‖v 1‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 2‖, norm_nonneg (v 1)]
    have vanish₂ : ‖v 2‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, norm_nonneg (v 2)]
    fin_cases i
    · exact norm_eq_zero.mp vanish₀
    · exact norm_eq_zero.mp vanish₁
    · exact norm_eq_zero.mp vanish₂
  let m (i : Fin 4 × Fin 2) := expectation v (pairOperator i) / (s:ℂ)
  have opposite (i : Fin 4) : ‖m (i,1)‖ = ‖m (i,0)‖ := by
    simp [m, pairOperator, expAdjoint]
  have normalized : ∑ i, ‖m (i,0)‖^2 = 1 := by
    simp only [m, pairOperator, ite_true, expFrame, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos s_pos, div_pow, ← Finset.sum_div, qutrit_frame_parseval]
    exact div_self (pow_ne_zero 2 (ne_of_gt s_pos))
  apply bell_line_bound h c m c₀ positive reciprocal opposite normalized
  have eq := expCombination v c₀ c
  have vanish : expectation v (bellCombination c₀ c) = 0 := by simp [expectation, null]
  rw [vanish, expOne] at eq
  change 0 = c₀ * (s:ℂ) + _ at eq
  simp only [m, ← mul_div_assoc, ← Finset.sum_div]
  rw [← neg_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt s_pos))]
  linear_combination -eq

private noncomputable def commonRay (i : Fin 4) : Fin 3 → ℂ :=
  ![![1,0,0], ![1,1,1], ![1,1,omega], ![1,1,conj omega]] i

private theorem omega_unit : omega * conj omega = 1 := by
  rw [Complex.mul_conj]
  suffices h : Complex.normSq omega=1 by simp [h]
  simp only [omega, Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

private theorem commonRay_fixed (i : Fin 4) (b : Fin 2) :
    (pairOperator (i,b)).mulVec (commonRay i) = commonRay i := by
  fin_cases i <;> fin_cases b <;> ext j : 1 <;> fin_cases j <;>
    simp [pairOperator, weylPositive, commonRay, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.conjTranspose_apply, omega_unit,
      mul_comm (conj omega) omega]

/-- For the coefficient of the identity equal to -1 in the quadratic form,
testing every singular Weyl combination is equivalent to the four line budgets. -/
theorem bell_line_iff (h : Fin 4 × Fin 2 → ℝ) (positive : ∀ k, 0 < h k) :
    (∀ (c : Fin 4 × Fin 2 → ℂ) (c₀ : ℂ),
      (bellCombination c₀ c).det=0 → ‖c₀‖^2 ≤ ∑ z, h z * ‖c z‖^2) ↔
    ∀ i, (h (i,0))⁻¹ + (h (i,1))⁻¹ ≤ 1 := by
  constructor
  · intro all i
    let s := (h (i,0))⁻¹ + (h (i,1))⁻¹
    let coeff (z : Fin 4 × Fin 2) : ℂ := if z.1=i then ((h z)⁻¹:ℝ) else 0
    have inverse (z : Fin 4 × Fin 2) : h z * ((h z)⁻¹)^2 = (h z)⁻¹ := by
      field_simp [ne_of_gt (positive z)]
    have ne_ray : commonRay i ≠ 0 := by
      intro eq
      have ev := congrFun eq 0
      fin_cases i <;> simp [commonRay] at ev
    have singular : (bellCombination (-(s:ℂ)) coeff).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨commonRay i,ne_ray,?_⟩
      simp only [bellCombination, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.sum_mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, coeff]
      rw [Finset.sum_eq_single i]
      · simp only [commonRay_fixed, ← add_smul]
        simp [s]
      · intro b _ ne
        simp [ne]
      · simp
    have result := all coeff (-(s:ℂ)) singular
    have norm_s : ‖(-(s:ℂ))‖ = s := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact add_nonneg (inv_nonneg.mpr (positive _).le) (inv_nonneg.mpr (positive _).le)
    have norm_coeff (z : Fin 4 × Fin 2) : ‖coeff z‖ = if z.1=i then (h z)⁻¹ else 0 := by
      split_ifs with e <;> simp [coeff, e, Real.norm_eq_abs, (positive z).le]
    simp only [norm_s, Fintype.sum_prod_type, Fin.sum_univ_two, norm_coeff] at result
    have card : (∑ t : Fin 4,
       (h (t,0) * (if t=i then (h (t,0))⁻¹ else 0)^2 +
        h (t,1) * (if t=i then (h (t,1))⁻¹ else 0)^2)) = s := by
      rw [Finset.sum_eq_single i]
      · simp only [if_true, inverse, s]
      · intro b _ ne
        simp [ne]
      · simp
    rw [card] at result
    have ps : 0 < s := add_pos (inv_pos.mpr (positive _)) (inv_pos.mpr (positive _))
    change s ≤ 1
    nlinarith
  · intro budgets c c₀ sing
    exact bell_line_bound_of_det_zero h c c₀ positive budgets sing

end WernerBell

#print axioms WernerBell.weighted_frame
#print axioms WernerBell.bell_line_bound
#print axioms WernerBell.qutrit_frame_parseval
#print axioms WernerBell.bell_line_bound_of_det_zero
#print axioms WernerBell.bell_line_iff
