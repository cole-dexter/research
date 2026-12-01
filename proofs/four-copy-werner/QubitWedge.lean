import Mathlib

/-! # Matrix and quadratic-form identities for the qubit spin-flip wedge

The spin flip on one physical qubit uses the real matrix `!![0, -1; 1, 0]`.
The scalar lower bound uses two explicit input estimates: the symplectic
trace bound and the weighted Cauchy–Schwarz bound for the two rectangles.
-/

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace WernerQubitWedge

abbrev Two := Fin 2
abbrev Mat := Matrix Two Two ℂ

/-- The real skew matrix in the physical spin flip. -/
def J : Mat := !![0, -1; 1, 0]

/-- Bob's contracted two-column matrix for one active excitation site. -/
def flip (U : Mat) : Mat := J * U.map (starRingEnd ℂ) * J

theorem flip_adjoint (U : Mat) : (flip U)ᴴ = -U.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [flip, J, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two, Matrix.map_apply, Matrix.neg_apply] <;> simp

theorem spinflip_product (U : Mat) : U * (flip U)ᴴ = (-U.det) • (1 : Mat) := by
  rw [flip_adjoint, Matrix.mul_neg, Matrix.mul_adjugate, neg_smul]

theorem spinflip_product_reverse (U : Mat) :
    flip U * Uᴴ = (star (-U.det)) • (1 : Mat) := by
  simpa using congrArg Matrix.conjTranspose (spinflip_product U)

theorem spinflip_gram (U : Mat) : (flip U)ᴴ * flip U = (Uᴴ * U).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [flip, J, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two, Matrix.map_apply] <;> simp <;> ring

/-- `survival m` is the fraction of the diagonal quadratic energy retained
after estimating the mixed term for a mask of size `m`. -/
def survival (m : ℕ) : ℝ := 1 - 2 * (1/2:ℝ)^m

/-- A Cauchy–Schwarz lower bound retaining the full dependence on mask size. -/
theorem masked_gap (m : ℕ) (p q d : ℝ) (δ z : ℂ)
    (hd : ‖δ‖ ≤ 2*d) (hcs : d * ‖z‖ ≤ p*q) :
    survival m * (p^2+q^2) ≤
      p^2+q^2+2*(-(1/2:ℝ))^m*(δ*z).re := by
  have hprod : ‖δ*z‖ ≤ 2*(p*q) := calc
    ‖δ*z‖ = ‖δ‖ * ‖z‖ := norm_mul _ _
    _ ≤ (2*d) * ‖z‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ 2*(p*q) := by linarith
  have habs : |(-(1/2:ℝ))^m * (δ*z).re| ≤ (1/2:ℝ)^m * (2*(p*q)) := by
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hprod) (by positivity)
  have hlo := (abs_le.mp habs).1
  have hsquare : 0 ≤ (1/2:ℝ)^m * (p-q)^2 := by positivity
  unfold survival
  nlinarith

theorem survival_pos {m : ℕ} (hm : 2 ≤ m) : 0 < survival m := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hm
  unfold survival
  norm_num at h ⊢
  linarith

/-- A computational word indexes one coefficient of an `m`-qubit ket. -/
def Word : ℕ → Type
  | 0 => Unit
  | m+1 => Fin 2 × Word m

/-- The bilinear contraction with the tensor power of `J`, ordered by the
first qubit. The minus sign is the upper-right entry of `J`. -/
def pairing : (m : ℕ) → (Word m → ℂ) → (Word m → ℂ) → ℂ
  | 0, a, b => a () * b ()
  | m+1, a, b =>
    pairing m (fun w => a (1,w)) (fun w => b (0,w)) -
    pairing m (fun w => a (0,w)) (fun w => b (1,w))

theorem pairing_swap (m : ℕ) (a b : Word m → ℂ) :
    pairing m b a = (-1:ℂ)^m * pairing m a b := by
  induction m with
  | zero => simp [pairing, mul_comm]
  | succ m ih =>
    simp only [pairing, pow_succ]
    rw [ih (fun w => a (0,w)) (fun w => b (1,w)),
        ih (fun w => a (1,w)) (fun w => b (0,w))]
    ring

theorem even_mask_trace {m : ℕ} (hm : Even m) (a b : Word m → ℂ) :
    pairing m a b - pairing m b a = 0 := by
  rw [pairing_swap, hm.neg_one_pow]
  ring

theorem odd_mask_trace {m : ℕ} (hm : Odd m) (a b : Word m → ℂ) :
    pairing m a b - pairing m b a = 2 * pairing m a b := by
  rw [pairing_swap m a b, hm.neg_one_pow]
  ring

section Columns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Right multiplication of a pair of columns with values in any complex
Hilbert space, including the spectator space with its positive metric. -/
def rightMul (X : Two → E) (U : Mat) (i : Two) : E := ∑ j, U j i • X j

def columnsInner (X Y : Two → E) : ℂ := ∑ j, ⟪X j, Y j⟫_ℂ

def columnsSq (X : Two → E) : ℝ := ∑ j, ‖X j‖^2

private theorem rightMul_assoc (X : Two → E) (U V : Mat) :
    rightMul (rightMul X U) V = rightMul X (U*V) := by
  funext i
  simp only [rightMul, Matrix.mul_apply, Fin.sum_univ_two, smul_add, add_smul, smul_smul]
  module

private theorem rightMul_scalar (X : Two → E) (γ : ℂ) :
    rightMul X (γ • (1:Mat)) = fun i => γ • X i := by
  funext i
  fin_cases i <;> simp [rightMul, Matrix.one_apply]

private theorem columnsInner_transform (X Y : Two → E) (U V : Mat) :
    columnsInner (rightMul X U) (rightMul Y V) =
      ∑ j, ∑ k, (V*Uᴴ) k j * ⟪X j, Y k⟫_ℂ := by
  simp only [columnsInner, rightMul, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.conjTranspose_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.star_def]
  ring

private theorem columnsSq_smul (X : Two → E) (γ : ℂ) :
    columnsSq (fun i => γ • X i) = ‖γ‖^2 * columnsSq X := by
  simp [columnsSq, Fin.sum_univ_two, norm_smul, mul_pow, mul_add]

private theorem columnsInner_flip (X Y : Two → E) (U : Mat) :
    columnsInner (rightMul X U) (rightMul Y (flip U)) =
      star (-U.det) * columnsInner X Y := by
  rw [columnsInner_transform, spinflip_product_reverse]
  simp [Fin.sum_univ_two, columnsInner, Matrix.one_apply, mul_add, add_comm]

/-- The completed square for a singleton mask. Here the two original
spectator variations are parametrized as `X*U` and `Y*(flip U)`. For
invertible `U` this parametrizes arbitrary variations. The identity itself
also holds when the determinant vanishes. -/
theorem singleton_square (U : Mat) (X Y : Two → E) :
    columnsSq (rightMul (rightMul X U) (flip U)ᴴ) +
      columnsSq (rightMul (rightMul Y (flip U)) Uᴴ) -
      2 * ((-U.det) * columnsInner (rightMul X U) (rightMul Y (flip U))).re =
    ‖U.det‖^2 * columnsSq (fun i => X i - Y i) := by
  rw [rightMul_assoc, rightMul_assoc, spinflip_product, spinflip_product_reverse,
      rightMul_scalar, rightMul_scalar, columnsSq_smul, columnsSq_smul,
      columnsInner_flip, ← mul_assoc]
  simp only [star_neg, neg_mul_neg, Complex.star_def, Complex.norm_conj, norm_neg,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [columnsSq, columnsInner, Fin.sum_univ_two, @norm_sub_sq ℂ, Complex.mul_re,
    RCLike.re_to_complex]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The Gram matrix of two vectors in an arbitrary complex inner-product
space. The orthogonality estimate below uses its real determinant. -/
def gram (a b : E) : Mat := !![⟪a,a⟫_ℂ, ⟪a,b⟫_ℂ; ⟪b,a⟫_ℂ, ⟪b,b⟫_ℂ]

/-- The two-column Gram adjugate identity is independent of the dimension
of the space carrying the antiunitary spin flip. -/
theorem antiunitary_gram (T : E → E)
    (hT : ∀ u v, ⟪T u, T v⟫_ℂ = star ⟪u, v⟫_ℂ) (a b : E) :
    gram (T b) (-T a) = (gram a b).adjugate := by
  have hn (x : E) : ‖T x‖ = ‖x‖ := by
    have h := congrArg Complex.re (hT x x)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, Matrix.adjugate_fin_two, hT, hn]

theorem gram_det (a b : E) :
    (gram a b).det.re = ‖a‖^2 * ‖b‖^2 - ‖⟪a,b⟫_ℂ‖^2 := by
  simp only [gram, Matrix.det_fin_two_of, inner_self_eq_norm_sq_to_K]
  rw [← inner_conj_symm b a, Complex.mul_conj]
  norm_cast
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rfl

/-- Squared symplectic pairing is bounded by the Gram determinant when
`u` is the orthogonal, equal-length spin flip of the first column. -/
theorem symplectic_gram_bound (a b u : E) (hu : ‖u‖=‖a‖)
    (orth : ⟪a,u⟫_ℂ = 0) : ‖⟪u,b⟫_ℂ‖^2 ≤ (gram a b).det.re := by
  rw [gram_det]
  by_cases ha : a = 0
  · subst a
    have hu0 : u = 0 := norm_eq_zero.mp (by simpa using hu)
    simp [hu0]
  have ha0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  let c : ℂ := (‖a‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖a‖⁻¹ := by simp [c]
  have orthr : ⟪u,a⟫_ℂ = 0 := by rw [← inner_conj_symm]; simp [orth]
  have ho : Orthonormal ℂ (![c • a, c • u] : Fin 2 → E) := by
    constructor
    · intro i
      fin_cases i <;> simp [norm_smul, hc, hu, ha0]
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [inner_smul_left, inner_smul_right]
  have hB := ho.sum_inner_products_le (s := Finset.univ) b
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_smul_left, norm_mul, Complex.norm_conj, hc] at hB
  field_simp [ha0] at hB
  nlinarith

private theorem columns_cauchy (X Y : Two → E) :
    ‖columnsInner X Y‖^2 ≤ columnsSq X * columnsSq Y := by
  simp only [columnsInner, columnsSq, Fin.sum_univ_two]
  have h := (norm_add_le ⟪X 0,Y 0⟫_ℂ ⟪X 1,Y 1⟫_ℂ).trans
    (add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _))
  have h₂ := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
  nlinarith [sq_nonneg (‖X 0‖*‖Y 1‖-‖X 1‖*‖Y 0‖)]

/-- Weighted column Cauchy–Schwarz when the two weights have scalar
product. For the analytic application they are the positive square roots
of the two adjugate Gram matrices. -/
theorem weighted_cauchy (X Y : Two → E) (P Q : Mat) (γ : ℂ)
    (weights : Q*Pᴴ = γ • (1:Mat)) :
    (‖γ‖ * ‖columnsInner X Y‖)^2 ≤ columnsSq (rightMul X P) * columnsSq (rightMul Y Q) := by
  have hm : columnsInner (rightMul X P) (rightMul Y Q) = γ * columnsInner X Y := by
    rw [columnsInner_transform, weights]
    simp [Fin.sum_univ_two, columnsInner, Matrix.one_apply, mul_add]
  have hc := columns_cauchy (rightMul X P) (rightMul Y Q)
  rwa [hm, norm_mul] at hc

end Columns

end WernerQubitWedge
