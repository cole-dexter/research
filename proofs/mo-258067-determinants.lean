import Mathlib

namespace OMA.S_mo_258067

open Matrix

noncomputable section

abbrev Points (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

variable {n : ℕ}

def rays (p : Points n) (s : Fin (n+1) → ℝ) : Points n :=
  Matrix.of fun i j => p i j - s j

def project (p : Points n) (s : Fin (n+1) → ℝ) : Points n :=
  Matrix.of fun i j => s j + (2 / (1 - s ⬝ᵥ p i)) * (p i j - s j)

def edges (p : Points n) : Matrix (Fin n) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => p i.succ j - p 0 j

theorem det_project (p : Points n) (s : Fin (n+1) → ℝ) :
    (rays (project p s) s).det =
      (∏ i, 2 / (1 - s ⬝ᵥ p i)) * (rays p s).det := by
  rw [← det_mul_column]
  congr 1
  ext i j
  simp [project, rays]

private def stack (x : Fin (n+1) → ℝ) (E : Matrix (Fin n) (Fin (n+1)) ℝ) : Points n :=
  Matrix.of (Fin.cons x E)

@[simp] private lemma stack_zero (x : Fin (n+1) → ℝ) (E : Matrix (Fin n) (Fin (n+1)) ℝ) :
    stack x E 0 = x := rfl

@[simp] private lemma stack_succ (x : Fin (n+1) → ℝ) (E : Matrix (Fin n) (Fin (n+1)) ℝ)
    (i : Fin n) : stack x E i.succ = E i := rfl

private lemma det_stack_edges (p : Points n) (s : Fin (n+1) → ℝ) :
    (stack (p 0 - s) (edges p)).det = (rays p s).det := by
  apply det_eq_of_forall_row_eq_smul_add_const
    (fun i => if i = 0 then 0 else -1) 0 (by simp)
  intro i j
  cases i using Fin.cases with
  | zero => simp [rays]
  | succ i => simp [edges, rays]

private lemma det_stack_mul (x s : Fin (n+1) → ℝ) (E : Matrix (Fin n) (Fin (n+1)) ℝ)
    (he : ∀ i, E i ⬝ᵥ s = 0) :
    (stack x E).det * (stack s E).det = (x ⬝ᵥ s) * (E * Eᵀ).det := by
  have hsub :
      (stack x E * (stack s E)ᵀ).submatrix Fin.succ Fin.succ = E * Eᵀ := by
    ext i j
    simp [Matrix.mul_apply]
  have h1 : (stack x E * (stack s E)ᵀ) 0 0 = x ⬝ᵥ s := by
    simp [Matrix.mul_apply, dotProduct]
  have hz (i : Fin n) : (stack x E * (stack s E)ᵀ) i.succ 0 = 0 := by
    simpa [Matrix.mul_apply, dotProduct] using he i
  rw [← det_transpose (stack s E), ← det_mul, det_succ_column_zero, Fin.sum_univ_succ]
  simp [hz, h1, hsub, Fin.succAbove_zero]

private lemma det_stack_of_singular (x s : Fin (n+1) → ℝ)
    (E : Matrix (Fin n) (Fin (n+1)) ℝ) (hs : s ⬝ᵥ s = 1)
    (he : ∀ i, E i ⬝ᵥ s = 0) (h : (stack s E).det = 0) :
    (stack x E).det = 0 := by
  obtain ⟨v, hv, hvE⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have h0 : v 0 = 0 := by
    have hc := Matrix.dotProduct_mulVec v (stack s E) s
    rw [hvE, zero_dotProduct] at hc
    change (∑ i, v i * (stack s E i ⬝ᵥ s)) = 0 at hc
    simpa [Fin.sum_univ_succ, hs, he] using hc
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  rw [← hvE]
  funext j
  simp [vecMul_apply, dotProduct, Fin.sum_univ_succ, h0, col]

/-- The signed height is -2 for each projected ray, including when the
projected vertices are affinely dependent. -/
private lemma projected_height (p : Points n) (s : Fin (n+1) → ℝ) (hs : s ⬝ᵥ s = 1)
    (hd : ∀ i, 1 - s ⬝ᵥ p i ≠ 0) (i : Fin (n+1)) :
    (project p s i - s) ⬝ᵥ s = -2 := by
  have he : project p s i - s = (2 / (1 - s ⬝ᵥ p i)) • (p i - s) := by
    ext j
    simp [project]
  rw [he, smul_dotProduct, sub_dotProduct, hs, dotProduct_comm (p i) s, smul_eq_mul]
  field_simp [hd i]
  ring

theorem projected_gram_sq (p : Points n) (s : Fin (n+1) → ℝ) (hs : s ⬝ᵥ s = 1)
    (hd : ∀ i, 1 - s ⬝ᵥ p i ≠ 0) :
    4 * (edges (project p s) * (edges (project p s))ᵀ).det =
      ((∏ i, 2 / (1 - s ⬝ᵥ p i)) * (rays p s).det) ^ 2 := by
  rw [← det_project, ← det_stack_edges]
  let E := edges (project p s)
  let x := project p s 0 - s
  have hx : x ⬝ᵥ s = -2 := projected_height p s hs hd 0
  have he (i : Fin n) : E i ⬝ᵥ s = 0 := by
    change (project p s i.succ - project p s 0) ⬝ᵥ s = 0
    rw [← sub_sub_sub_cancel_right _ _ s, sub_dotProduct, projected_height p s hs hd,
      projected_height p s hs hd, sub_self]
  have hu := det_stack_mul s s E he
  rw [hs, one_mul] at hu
  have ha := det_stack_mul x s E he
  rw [hx, ← hu, ← mul_assoc] at ha
  have hm : (stack x E).det = -2 * (stack s E).det := by
    by_cases h : (stack s E).det = 0
    · rw [h, det_stack_of_singular x s E hs he h, mul_zero]
    exact mul_right_cancel₀ h ha
  change 4 * (E * Eᵀ).det = (stack x E).det ^ 2
  rw [hm, ← hu]
  ring

theorem projected_gram_volume (p : Points n) (s : Fin (n+1) → ℝ) (hs : s ⬝ᵥ s = 1)
    (hd : ∀ i, 1 - s ⬝ᵥ p i ≠ 0) :
    |(∏ i, 2 / (1 - s ⬝ᵥ p i)) * (rays p s).det| =
      2 * Real.sqrt (edges (project p s) * (edges (project p s))ᵀ).det := by
  rw [← Real.sqrt_sq_eq_abs, ← projected_gram_sq p s hs hd, Real.sqrt_mul (by norm_num)]
  norm_num

theorem sphere_denom_pos (s x : Fin (n+1) → ℝ) (hs : s ⬝ᵥ s = 1) (hx : x ⬝ᵥ x = 1)
    (hne : x ≠ s) : 0 < 1 - s ⬝ᵥ x := by
  have h : 0 < (x - s) ⬝ᵥ (x - s) := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) ?_
    exact Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hne))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hx, hs, dotProduct_comm x s] at h
  linarith

/-- The projected parallelepiped volume, without the simplex factor 1/n!. -/
theorem sphere_gram_volume (p : Points n) (s : Fin (n+1) → ℝ) (hs : s ⬝ᵥ s = 1)
    (hp : ∀ i, p i ⬝ᵥ p i = 1) (hne : ∀ i, p i ≠ s) :
    Real.sqrt (edges (project p s) * (edges (project p s))ᵀ).det =
      2 ^ n * |(rays p s).det| / ∏ i, (1 - s ⬝ᵥ p i) := by
  have hd (i) := sphere_denom_pos s (p i) hs (hp i) (hne i)
  have h := projected_gram_volume p s hs fun i => (hd i).ne'
  have ha : 0 < ∏ i, (2 / (1 - s ⬝ᵥ p i)) :=
    Finset.prod_pos fun i _ => div_pos (by norm_num) (hd i)
  rw [abs_mul, abs_of_pos ha, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_succ] at h
  linear_combination -h / 2

end

end OMA.S_mo_258067
