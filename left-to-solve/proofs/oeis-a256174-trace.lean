import Mathlib

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

/-!
# Spectral obstruction for the positive shear words of OEIS A256174

The permutation sends each pair of runs to the next pair.  The energy
identity and sign argument also work for a disjoint union of cycles.
-/

namespace OMA.S_oeis_a256174

open Finset
open scoped ComplexConjugate

/-- A discrete product rule for a single pair of shears. -/
private lemma shear_difference (x y : ℝ) (z u v u' v' : ℂ) (hx : 0 < x)
    (hu : u' - u = z * x * v) (hv : v' - v = z * y * u') :
    z ^ 2 * ((y * ‖u'‖ ^ 2 : ℝ) : ℂ) + ((‖u' - u‖ ^ 2 / x : ℝ) : ℂ) =
      z * (v' * conj u' - v * conj u) := by
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.sq_norm, Complex.sq_norm,
    ← Complex.mul_conj, ← Complex.mul_conj]
  have he : (u' - u) * conj (u' - u) / (x : ℂ) = z * v * (conj u' - conj u) := by
    rw [map_sub, hu]
    field_simp
  rw [he, sub_eq_iff_eq_add.mp hv]
  ring

section Cycles
variable {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x y : ι → ℝ)
    (z : ℂ) (u v : ι → ℂ)

/-- The boundary terms cancel by permutation invariance of the sum. -/
theorem shear_energy (hx : ∀ i, 0 < x i)
    (hu : ∀ i, u (σ i) - u i = z * x i * v i)
    (hv : ∀ i, v (σ i) - v i = z * y i * u (σ i)) :
    z ^ 2 * ((∑ i, y i * ‖u (σ i)‖ ^ 2 : ℝ) : ℂ) =
      -((∑ i, ‖u (σ i) - u i‖ ^ 2 / x i : ℝ) : ℂ) := by
  rw [← add_eq_zero_iff_eq_neg, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [shear_difference _ _ _ _ _ _ _ (hx _) (hu _) (hv _)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Equiv.sum_comp σ (fun i => v i * conj (u i)), sub_self, mul_zero]

/-- A nontrivial column has positive weighted mass in its first coordinate. -/
theorem shear_mass_pos (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hz : z ≠ 0) (hcol : ∃ i, u i ≠ 0 ∨ v i ≠ 0)
    (hu : ∀ i, u (σ i) - u i = z * x i * v i) :
    0 < ∑ i, y i * ‖u (σ i)‖ ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! hzero
    obtain ⟨i, hi⟩ := hcol
    have hn := mul_ne_zero (mul_ne_zero hz (Complex.ofReal_ne_zero.mpr (hx i).ne'))
      (hi.resolve_left (not_not.mpr (hzero i)))
    exact hn (by rw [← hu i, hzero, hzero, sub_self])
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hy i).le (sq_nonneg _))
    ⟨σ.symm j, mem_univ _, mul_pos (hy _) ?_⟩
  rw [Equiv.apply_symm_apply]
  exact pow_pos (norm_pos_iff.mpr hj) _

/-- Every nonzero spectral parameter of a nontrivial periodic column
    has strictly negative real square. -/
theorem shear_square_negative (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hz : z ≠ 0) (hcol : ∃ i, u i ≠ 0 ∨ v i ≠ 0)
    (hu : ∀ i, u (σ i) - u i = z * x i * v i)
    (hv : ∀ i, v (σ i) - v i = z * y i * u (σ i)) :
    ∃ t : ℝ, 0 < t ∧ z ^ 2 = -(t : ℂ) := by
  let A := ∑ i, y i * ‖u (σ i)‖ ^ 2
  let B := ∑ i, ‖u (σ i) - u i‖ ^ 2 / x i
  have hA : 0 < A := shear_mass_pos σ x y z u v hx hy hz hcol hu
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hx i).le
  have h : z ^ 2 * (A : ℂ) = -(B : ℂ) := shear_energy σ x y z u v hx hu hv
  have hn := Complex.ofReal_ne_zero.mpr hA.ne'
  have hB' : 0 < B := hB.lt_of_ne fun hb =>
    (mul_ne_zero (pow_ne_zero 2 hz) hn) (by rw [h, ← hb]; simp)
  refine ⟨B / A, div_pos hB' hA, ?_⟩
  rw [Complex.ofReal_div, ← neg_div, eq_div_iff hn]
  exact h

end Cycles

open Matrix
noncomputable section

/-- A run of X of length x followed by a run of Y of length y. -/
def runPair (z : ℂ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, z*x; z*y, 1 + z*y*(z*x)]

/-- Matrix of the first m pairs in chronological order. -/
def runProduct (z : ℂ) (x y : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | m+1 => runPair z (x m) (y m) * runProduct z x y m

theorem runProduct_det (z : ℂ) (x y : ℕ → ℝ) (m : ℕ) :
    (runProduct z x y m).det = 1 := by
  induction m with
  | zero => simp [runProduct]
  | succ m ih =>
    rw [runProduct, det_mul, ih, det_fin_two]
    simp [runPair]
    ring

private lemma column_fixed (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : A.det = 1) (htr : A.trace = 2) :
    ∃ w, w ≠ 0 ∧ A *ᵥ w = w := by
  have h : (A-1).det = 0 := by
    rw [det_fin_two] at hdet ⊢
    rw [trace_fin_two] at htr
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    linear_combination hdet - htr
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] using
    Matrix.exists_mulVec_eq_zero_iff.mpr h

/-- Trace two forces a strictly negative real square for all positive
    lengths and any positive number of pairs. -/
theorem trace_root_square (m : ℕ) (hm : 0 < m) (z : ℂ) (hz : z ≠ 0)
    (x y : ℕ → ℝ) (hx : ∀ i < m, 0 < x i) (hy : ∀ i < m, 0 < y i)
    (htrace : (runProduct z x y m).trace = 2) :
    ∃ t : ℝ, 0 < t ∧ z ^ 2 = -(t : ℂ) := by
  obtain ⟨w, hw, hw'⟩ := column_fixed _ (runProduct_det z x y m) htrace
  cases m with
  | zero => exact (lt_irrefl 0 hm).elim
  | succ m =>
    let c (k : ℕ) := runProduct z x y k *ᵥ w
    have hc : c (m+1) = c 0 := by
      change runProduct z x y (m+1) *ᵥ w = runProduct z x y 0 *ᵥ w
      rw [hw', runProduct, one_mulVec]
    let σ := finRotate (m+1)
    have step (i : Fin (m+1)) :
        c (σ i).val = runPair z (x i.val) (y i.val) *ᵥ c i.val := by
      have h : c (σ i).val = c (i.val+1) := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · unfold σ
          rw [finRotate_last]
          exact hc.symm
        · exact congrArg c (congrArg Fin.val (finRotate_of_lt j.isLt))
      rw [h]
      unfold c
      rw [runProduct, Matrix.mulVec_mulVec]
    refine shear_square_negative σ (fun i => x i.val) (fun i => y i.val) z
      (fun i => c i.val 0) (fun i => c i.val 1) (fun i => hx i.val i.isLt)
      (fun i => hy i.val i.isLt) hz ⟨0, ?_⟩ ?_ ?_
    · change c 0 0 ≠ 0 ∨ c 0 1 ≠ 0
      simp only [c, runProduct, Matrix.one_mulVec]
      by_contra! h
      apply hw
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    · intro i
      rw [step]
      simp [runPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro i
      rw [step]
      simp [runPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

end

open Polynomial

/-- A factor for each root counted with multiplicity. -/
theorem positive_factors (P : ℂ[X]) (hp : P.eval 0 ≠ 0)
    (hroots : ∀ a : ℂ, P.eval a = 0 → ∃ t : ℝ, 0 < t ∧ a = -(t : ℂ)) :
    ∃ W : Multiset ℝ, W.card = P.natDegree ∧ (∀ w ∈ W, 0 < w) ∧
      ∀ a : ℂ, P.eval a = P.eval 0 * (W.map (fun w : ℝ => 1 + (w : ℂ) * a)).prod := by
  let w : ℂ → ℝ := fun a => (-a.re)⁻¹
  have hP : P ≠ 0 := fun h => hp (by simp [h])
  have hs := IsAlgClosed.splits P
  refine ⟨P.roots.map w, by rw [Multiset.card_map, hs.natDegree_eq_card_roots], ?_, ?_⟩
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨t, ht, rfl⟩ := hroots a ((mem_roots hP).mp ha)
    simpa [w] using inv_pos.mpr ht
  · intro a
    rw [hs.eval_eq_prod_roots a, hs.eval_eq_prod_roots 0, mul_assoc,
      Multiset.map_map, ← Multiset.prod_map_mul]
    congr 2
    refine Multiset.map_congr rfl fun z hz => ?_
    obtain ⟨t, ht, rfl⟩ := hroots z ((mem_roots hP).mp hz)
    have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
    simp only [Function.comp_apply, w, Complex.neg_re, Complex.ofReal_re, neg_neg,
      Complex.ofReal_inv]
    field_simp
    ring

/-- Once the even trace expansion is supplied, the positive linear factors
    follow from the shear recurrence and the fundamental theorem of algebra. -/
theorem trace_positive_factors (m : ℕ) (hm : 0 < m) (x y : ℕ → ℝ)
    (hx : ∀ i < m, 0 < x i) (hy : ∀ i < m, 0 < y i)
    (P : ℂ[X]) (hp : P.eval 0 ≠ 0)
    (hpoly : ∀ z : ℂ, (runProduct z x y m).trace - 2 = z ^ 2 * P.eval (z ^ 2)) :
    ∃ W : Multiset ℝ, W.card = P.natDegree ∧ (∀ w ∈ W, 0 < w) ∧
      ∀ z : ℂ, (runProduct z x y m).trace - 2 =
        P.eval 0 * z ^ 2 * (W.map (fun w : ℝ => 1 + (w : ℂ) * z ^ 2)).prod := by
  have hroots (a : ℂ) (ha : P.eval a = 0) : ∃ t : ℝ, 0 < t ∧ a = -(t : ℂ) := by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < 2 by decide)
    have hz : z ≠ 0 := by
      rintro rfl
      exact hp (by simpa using ha)
    exact trace_root_square m hm z hz x y hx hy (sub_eq_zero.mp (by rw [hpoly, ha, mul_zero]))
  obtain ⟨W, hc, hw, hev⟩ := positive_factors P hp hroots
  refine ⟨W, hc, hw, fun z => ?_⟩
  rw [hpoly, hev]
  ring

/-- The four entries take the forms 1 + z²A, zB, zC, 1 + z²D, with all
    polynomials evaluated at z². At every step the highest degree comes
    from the bottom right entry. -/
private theorem trace_data (x y : ℕ → ℝ) (k : ℕ)
    (hx : ∀ i < k + 1, 0 < x i) (hy : ∀ i < k + 1, 0 < y i) :
    ∃ A B R D : ℂ[X],
      (∀ z : ℂ, runProduct z x y (k+1) =
        !![1 + z^2 * A.eval (z^2), z * B.eval (z^2);
           z * R.eval (z^2), 1 + z^2 * D.eval (z^2)]) ∧
      B.eval 0 = ∑ i ∈ range (k+1), (x i : ℂ) ∧
      R.eval 0 = ∑ i ∈ range (k+1), (y i : ℂ) ∧
      (A+D).eval 0 = B.eval 0 * R.eval 0 ∧
      A.natDegree ≤ k ∧ B.natDegree ≤ k ∧ R.natDegree ≤ k ∧
      D.natDegree = k ∧ D ≠ 0 ∧ (A+D).natDegree = k := by
  induction k with
  | zero =>
    have hx0 := Complex.ofReal_ne_zero.mpr (hx 0 (by decide)).ne'
    have hy0 := Complex.ofReal_ne_zero.mpr (hy 0 (by decide)).ne'
    refine ⟨0, C (x 0 : ℂ), C (y 0 : ℂ), C ((x 0 : ℂ) * y 0), ?_, ?_⟩
    · intro z
      simp [runProduct, runPair]
      ring
    · simp [hx0, hy0]
      rw [← map_mul, natDegree_C]
  | succ k ih =>
    obtain ⟨A, B, R, D, hmat, hb, hr, h0, hA, hB, hR, hD, hn, _⟩ :=
      ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
    let a : ℂ := x (k+1)
    let b : ℂ := y (k+1)
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (hx (k+1) (by omega)).ne'
    have hbb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (hy (k+1) (by omega)).ne'
    let A' := A + C a * R
    let B' := B + C a * (1 + X * D)
    let R' := R + C b * (1 + X * A')
    let D' := D + C b * B'
    have degA : A'.natDegree ≤ k :=
      natDegree_add_le_of_degree_le hA ((natDegree_C_mul_le _ _).trans hR)
    have degB : B'.natDegree = k+1 := by
      have h1 : (1 + X * D).natDegree = k+1 := by
        rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_mul hn, hD]
        simp [natDegree_X_mul hn, hD]
      have h2 : (C a * (1 + X * D)).natDegree = k+1 := by rw [natDegree_C_mul ha, h1]
      unfold B'
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega), h2]
    have degR : R'.natDegree ≤ k+1 := by
      refine natDegree_add_le_of_degree_le (by omega : R.natDegree ≤ k+1)
        ((natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (by simp) ?_))
      exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    have degD : D'.natDegree = k+1 := by
      have hh : (C b * B').natDegree = k+1 := by rw [natDegree_C_mul hbb, degB]
      unfold D'
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hh]
    refine ⟨A', B', R', D', ?_, ?_, ?_, ?_, by omega, degB.le, degR, degD,
      ne_zero_of_natDegree_gt (n := 0) (by omega), ?_⟩
    · intro z
      rw [runProduct, hmat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, runPair, D', R', B', A', a, b] <;> ring
    · simp [B', hb, a, sum_range_succ _ (k+1)]
    · simp [R', hr, b, sum_range_succ _ (k+1)]
    · rw [eval_add] at h0
      simp [D', R', B', A']
      linear_combination h0
    · rw [natDegree_add_eq_right_of_natDegree_lt (by omega), degD]

/-- The full positive factorization of the trace for positive alternating
    runs. No balance or integrality assumptions are required. -/
theorem runProduct_factorization (x y : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hx : ∀ i < m, 0 < x i) (hy : ∀ i < m, 0 < y i) :
    ∃ W : Multiset ℝ, W.card = m - 1 ∧ (∀ w ∈ W, 0 < w) ∧
      ∀ z : ℂ, (runProduct z x y m).trace - 2 =
        (∑ i ∈ range m, (x i : ℂ)) * (∑ i ∈ range m, (y i : ℂ)) * z^2 *
          (W.map (fun w : ℝ => 1 + (w : ℂ) * z ^ 2)).prod := by
  cases m with
  | zero => exact (lt_irrefl 0 hm).elim
  | succ k =>
    obtain ⟨A, B, R, D, hmat, hb, hr, h0, _, _, _, _, _, hdeg⟩ := trace_data x y k hx hy
    rw [hb, hr] at h0
    have hpos (f : ℕ → ℝ) (hf : ∀ i < k+1, 0 < f i) :
        (∑ i ∈ range (k+1), (f i : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sum]
      exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos
        (fun i hi => hf i (Finset.mem_range.mp hi)) (nonempty_range_iff.mpr (by omega))).ne'
    have hp : (A+D).eval 0 ≠ 0 := h0.symm ▸ mul_ne_zero (hpos x hx) (hpos y hy)
    have hpoly (z : ℂ) :
        (runProduct z x y (k+1)).trace - 2 = z^2 * (A+D).eval (z^2) := by
      rw [hmat, trace_fin_two, eval_add]
      simp
      ring
    obtain ⟨W, hw, hpw, h⟩ := trace_positive_factors _ hm x y hx hy (A+D) hp hpoly
    refine ⟨W, hw.trans hdeg, hpw, fun z => ?_⟩
    rw [h z, h0]

end OMA.S_oeis_a256174
