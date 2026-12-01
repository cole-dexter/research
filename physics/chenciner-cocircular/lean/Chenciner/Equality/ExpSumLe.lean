/-
Blueprint G1a: the exponential sum of the left exterior source of a normalised configuration is
`P(s) / (e^{sL} - 1)`, and Lemma 1 (B11, `d = 1`) bounds it by `1 / (e^s - 1)`.  Sorry-free.
-/
import Chenciner.Lift
import Chenciner.Quadrature.Corollaries

open scoped BigOperators

namespace Chenciner

namespace EqCase

variable {n : ℕ}

/-- **G1a.** `P(s) (e^s - 1) ≤ e^{sL} - 1`. -/
theorem expSum_le (c : NormCfg n) {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) ≤ Real.exp (s * c.L) - 1 := by
  obtain ⟨hsum, hle⟩ := quadrature_exp one_pos c.sepSource_left hs
  have hL := c.L_pos
  have hsL : 0 < s * c.L := mul_pos hs hL
  set r := Real.exp (-(s * c.L)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  have hfib : ∀ j : Fin n,
      HasSum (fun m : ℕ => c.srcQ (j, m) * Real.exp (-(s * c.leftT (j, m))))
        (c.q j * Real.exp (s * c.x j) * (r / (1 - r))) := by
    intro j
    have hg := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (c.q j * Real.exp (s * c.x j) * r)
    have e1 : (fun m : ℕ => c.srcQ (j, m) * Real.exp (-(s * c.leftT (j, m))))
        = fun m : ℕ => c.q j * Real.exp (s * c.x j) * r * r ^ m := by
      funext m
      simp only [NormCfg.srcQ, NormCfg.leftT, hr]
      rw [← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    have e2 : c.q j * Real.exp (s * c.x j) * (r / (1 - r))
        = c.q j * Real.exp (s * c.x j) * r * (1 - r)⁻¹ := by
      rw [div_eq_mul_inv]; ring
    rw [e1, e2]
    exact hg
  have h1 := hsum.hasSum.prod_fiberwise hfib
  have h2 := h1.unique (hasSum_fintype _)
  rw [h2, ← Finset.sum_mul] at hle
  have hpos1 : 0 < Real.exp s - 1 := by linarith [Real.add_one_lt_exp hs.ne']
  have hpos2 : 0 < Real.exp (s * c.L) - 1 := by linarith [Real.add_one_lt_exp hsL.ne']
  have he : r / (1 - r) = 1 / (Real.exp (s * c.L) - 1) := by
    rw [hr, Real.exp_neg]
    have := (Real.exp_pos (s * c.L)).ne'
    field_simp
  rw [he, mul_one, mul_one_div, div_le_div_iff₀ hpos2 hpos1, one_mul] at hle
  exact hle

end EqCase

end Chenciner
