import Mathlib.Tactic

/-! Scalar transfer for the one-boundary-summand theorem. The cardinality
estimate and the published mixed-subdivision bound are geometric inputs. -/
namespace PlanarTriangulation.BoundarySummand

private theorem core (a u v : ℝ) (ha : 8 ≤ a) (hv : 1 ≤ v) (hvu : v ≤ u)
    (h : u ≤ a - 1 ∨ u ≤ 5 * v) : u^2 + v^2 - a ≤ (a - 2) * u * v := by
  have hu : 1 ≤ u := by linarith
  rcases h with h | h
  · have h₁ := mul_nonneg (show 0 ≤ u+1 by linarith) (sub_nonneg.mpr h)
    have h₃ := mul_nonneg (show 0 ≤ v-1 by linarith)
      (show 0 ≤ (a-2)*u-v-1 by nlinarith [mul_nonneg (show 0 ≤ a-4 by linarith)
                                                   (show 0 ≤ u by linarith)])
    nlinarith only [h₁,h₃]
  · have h₁ := mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr h)
    have h₂ := mul_nonneg (show 0 ≤ v by linarith) (sub_nonneg.mpr hvu)
    have h₃ := mul_nonneg (show 0 ≤ a-8 by linarith)
      (mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ v by linarith))
    nlinarith only [ha,h₁,h₂,h₃]

/-- With at least one occupied interior point, the two estimates on the mixed
gain imply the square-root triangulation inequality for all real parameters. -/
theorem sqrt_transfer (a q i M : ℝ) (ha : 8 ≤ a) (hi : 1 ≤ i) (hiq : i ≤ q)
    (hg : 2 * Real.sqrt (a-2) * (Real.sqrt q + Real.sqrt i) ≤ M)
    (hb : (a-1)^2 < q → 25*i < q → a + q - 3*i - 2 ≤ M) :
    Real.sqrt (q+i-2) + Real.sqrt a ≤ Real.sqrt (q+i-2+a+M) := by
  have ha0 : 0 ≤ a := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hi0 : 0 ≤ i := by linarith
  have hbase : 0 ≤ q+i-2 := by linarith
  have huv := Real.sqrt_le_sqrt hiq
  have hv : 1 ≤ Real.sqrt i := by
    simpa using Real.sqrt_le_sqrt hi
  have hM : 0 ≤ M := le_trans (by positivity) hg
  have hs : 4*a*(q+i-2) ≤ M^2 := by
    by_cases h : q ≤ (a-1)^2 ∨ q ≤ 25*i
    · have h' : Real.sqrt q ≤ a-1 ∨ Real.sqrt q ≤ 5*Real.sqrt i := by
        rcases h with h | h
        · exact Or.inl (Real.sqrt_le_iff.mpr ⟨by linarith,h⟩)
        · apply Or.inr
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, ?_⟩
          nlinarith only [h, Real.sq_sqrt hi0]
      have hc := core a _ _ ha hv huv h'
      rw [Real.sq_sqrt hq0, Real.sq_sqrt hi0] at hc
      have heq : (2*Real.sqrt (a-2)*(Real.sqrt q+Real.sqrt i))^2 =
          4*(a-2)*(q+i+2*Real.sqrt q*Real.sqrt i) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ a-2 by linarith)]
        rw [add_sq, Real.sq_sqrt hq0, Real.sq_sqrt hi0]
        ring
      have hsq := (sq_le_sq₀ (by positivity) hM).mpr hg
      rw [heq] at hsq
      nlinarith only [hc,hsq]
    · push Not at h
      obtain ⟨hbig, hthin⟩ := h
      have hprod := mul_nonneg (show 0 ≤ a-8 by linarith) ha0
      have hqa : 6*a ≤ q := by nlinarith only [hbig,hprod]
      have hlow : 22*q/25 ≤ M := by linarith [hb hbig hthin]
      have hsq := (sq_le_sq₀ (show 0 ≤ 22*q/25 by positivity) hM).mpr hlow
      have h₁ := mul_nonneg (sub_nonneg.mpr hqa) hq0
      have h₂ := mul_nonneg (show 0 ≤ q-25*i by linarith) ha0
      nlinarith only [hsq,h₁,h₂,sq_nonneg q,ha0]
  have hr : (2*Real.sqrt (q+i-2)*Real.sqrt a)^2 = 4*a*(q+i-2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hbase, Real.sq_sqrt ha0]
    ring
  have hx : 2*Real.sqrt (q+i-2)*Real.sqrt a ≤ M := by
    apply (sq_le_sq₀ (by positivity) hM).mp
    rwa [hr]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hx, Real.sq_sqrt hbase, Real.sq_sqrt ha0]

#print axioms sqrt_transfer
end PlanarTriangulation.BoundarySummand
