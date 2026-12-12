import Mathlib.Tactic

namespace PlanarTriangulation.MixedSubdivision.EvenDimensionalSkeletonAndJoins

/-!
# Auxiliary algebraic certificates for Paper IV

These statements concern scalar bounds and explicit matrices. The geometric
classification of cells, the existence of a compatible subdivision, and the
simultaneous lower bounds on its three mixed-cell counts are written arguments.
In dimension four the counts carry weights 4, 6 and 4.
-/

/-- Sum the assumed normalized-volume inequalities over cell types. -/
theorem latticeMixedVolumeCeiling {d : ℕ} (m vol_k : ℕ → ℤ)
    (hdet : ∀ k ∈ Finset.range (d + 1), (Nat.choose d k : ℤ) * m k ≤ vol_k k) :
    (∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℤ) * m k) ≤
      ∑ k ∈ Finset.range (d + 1), vol_k k := by
  exact Finset.sum_le_sum hdet

/-- Edge determinants of the three candidate unit-step simplex types,
with multiplicities (2,2,1), (2,1,2) and (1,2,2), respectively. -/
theorem fourDimThreeSegmentUnimodularDeterminants (i j k : ℝ) :
    let M221 : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0, 0;
         0, 1, 0, 0;
        -i, j, 1, 0;
         k - i, k, 0, 1]
    let M212 : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0, 0;
         1, 1, 0, 0;
        -i, j, 1, 0;
         k - i, k, 0, 1]
    let M122 : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 0, 0;
         1, 1, 0, 0;
        -i, j, 1, 0;
         k - i, k, 0, 1]
    Matrix.det M221 = 1 ∧ Matrix.det M212 = 1 ∧ Matrix.det M122 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]

/-- For `u` the nonnegative fourth root of `3m²`, the smaller of the two
proposed weighted bounds already gives a strict inequality. -/
theorem fourDimThreeSegmentEq5Dominance {m u : ℝ}
    (hm : 1 ≤ m) (hu : 0 ≤ u) (hT : u ^ 4 = 3 * m ^ 2) :
    (u + 1) ^ 4 < 7 * m ^ 2 + 22 * m + 1 := by
  have hlarge : 1 < u := by
    by_contra! h
    have h4 := pow_le_pow_left₀ hu h 4
    nlinarith [sq_nonneg (m - 1)]
  have hcross : 38 * u ^ 2 ≤ 66 * m := by
    have hsquare : (38 * u ^ 2) ^ 2 ≤ (66 * m) ^ 2 := by
      linarith only [hT, sq_nonneg m]
    exact le_of_sq_le_sq hsquare (by positivity)
  have hpos : 0 < 4 * u * (u - 1) * ((u - 1) ^ 2 + 2) := by
    have hdiff : 0 < u - 1 := sub_pos.mpr hlarge
    positivity
  linarith only [hpos, hcross, hT]

/-- A three-segment flag in either branch suffices. The generic branch
gives a linear term of `22m`, and the exceptional branch gives `24m`. -/
theorem fourDimThreeSegmentFlagBounds {m u M31 M22 M13 : ℝ}
    (hm : 1 ≤ m) (hu : 0 ≤ u) (hT : u ^ 4 = 3 * m ^ 2)
    (h31 : m ^ 2 + 2 * m ≤ M31)
    (hflag : (m ≤ M22 ∧ 2 * m ≤ M13) ∨ (2 * m ≤ M22 ∧ m ≤ M13)) :
    let normM := 3 * m ^ 2 + 4 * M31 + 6 * M22 + 4 * M13 + 1
    (u + 1) ^ 4 < normM ∧ 7 * m ^ 2 + 22 * m + 1 ≤ normM ∧
      (2 * m ≤ M22 → 7 * m ^ 2 + 24 * m + 1 ≤ normM) := by
  dsimp
  have hbound : 7 * m ^ 2 + 22 * m + 1 ≤
      3 * m ^ 2 + 4 * M31 + 6 * M22 + 4 * M13 + 1 := by
    rcases hflag with ⟨h22, h13⟩ | ⟨h22, h13⟩ <;> linarith
  refine ⟨lt_of_lt_of_le (fourDimThreeSegmentEq5Dominance hm hu hT) hbound, hbound, ?_⟩
  intro h22
  have h13 : m ≤ M13 := by
    rcases hflag with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  linarith only [h31, h22, h13]

/-- Arithmetic consequences of the proposed boundary count
`2 * tau1 + b1 * m2` for a plane–segment join. -/
theorem fourDimTwoOneJoinBoundaryBounds {tau1 b1 m2 : ℝ}
    (htau : 0 ≤ tau1) (hb : 3 ≤ b1) (hm : 0 ≤ m2) :
    2 * tau1 + 3 * m2 ≤ 2 * tau1 + b1 * m2 ∧
    24 * (tau1 * m2) ≤ (2 * tau1 + b1 * m2) ^ 2 := by
  have h1 : 3 * m2 ≤ b1 * m2 := mul_le_mul_of_nonneg_right hb hm
  constructor
  · linarith
  · have h2 : (2 * tau1 + 3 * m2) ^ 2 - 24 * (tau1 * m2) = (2 * tau1 - 3 * m2) ^ 2 := by ring
    have h3 : (2 * tau1 + 3 * m2) ^ 2 ≤ (2 * tau1 + b1 * m2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * tau1 - 3 * m2)]

/-- For a prism count of `4m²`, the proposed three simultaneous flag bounds
give a weighted count of at least `8m² + 28m + 1`, above the target. -/
theorem fourDimPrismFlagBound {m u M31 M22 M13 : ℝ}
    (hm : 1 ≤ m) (hu : 0 ≤ u) (hT : u ^ 4 = 4 * m ^ 2)
    (h31 : m ^ 2 + 3 * m ≤ M31) (h22 : 2 * m ≤ M22) (h13 : m ≤ M13) :
    (u + 1) ^ 4 < 8 * m ^ 2 + 28 * m + 1 ∧
      8 * m ^ 2 + 28 * m + 1 ≤ 4 * m ^ 2 + 4 * M31 + 6 * M22 + 4 * M13 + 1 := by
  have hu2 : u ^ 2 = 2 * m := by
    apply (sq_eq_sq₀ (sq_nonneg u) (show 0 ≤ 2 * m by positivity)).mp
    linarith only [hT]
  have hlarge : 1 < u := by
    by_contra! h
    nlinarith
  have hpos : 0 < u ^ 2 * (u - 2) ^ 2 + 4 * u * (u - 1) := by
    have hdiff : 0 < u - 1 := sub_pos.mpr hlarge
    positivity
  exact ⟨by linarith only [hpos, hu2, hT], by linarith only [h31, h22, h13]⟩

#print axioms latticeMixedVolumeCeiling
#print axioms fourDimThreeSegmentUnimodularDeterminants
#print axioms fourDimThreeSegmentEq5Dominance
#print axioms fourDimThreeSegmentFlagBounds
#print axioms fourDimTwoOneJoinBoundaryBounds
#print axioms fourDimPrismFlagBound

end PlanarTriangulation.MixedSubdivision.EvenDimensionalSkeletonAndJoins
