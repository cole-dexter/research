import Mathlib.Tactic

/-! Algebraic reduction of a failed two-curve lower bound to bounded integral
mixed-area deficit. U and V include the half-degree shift. Geometry supplies
the two square estimates and the capped failure. -/
namespace PlanarTriangulation.FixedSummand

private theorem square_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by linarith)]

private theorem halfgap {s p : ℝ} (large : 4*p^2+10 ≤ s) :
    let δ := s-Real.sqrt (s^2-p^2)
    0 ≤ δ ∧ δ ≤ 1/4 ∧ 2*s*δ-δ^2=p^2 := by
  dsimp
  have hs : 10 ≤ s := by nlinarith [sq_nonneg p]
  have harg : 0 ≤ s^2-p^2 := by nlinarith [mul_nonneg (show 0≤s by linarith) (show 0≤s-1 by linarith)]
  have hroot := Real.sq_sqrt harg
  have ha := Real.sqrt_nonneg (s^2-p^2)
  have hb : Real.sqrt (s^2-p^2) ≤ s := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (s^2-p^2)+s by linarith), sq_nonneg p]
  have he : 2*s*(s-Real.sqrt (s^2-p^2))-(s-Real.sqrt (s^2-p^2))^2=p^2 := by nlinarith
  refine ⟨by linarith, ?_, he⟩
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) ha,
    mul_pos (show 0 < s-Real.sqrt (s^2-p^2)-1/4 by linarith) (show 0<s by linarith)]

/-- Real version. A failed capped bound leaves less than one unit of latitude
above the integral target. -/
theorem mixed_deficit_real {b p s U V M : ℝ} (hb : 3 ≤ b) (large : 4*p^2+10 ≤ s)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hm : s ≤ M)
    (u_sq : s^2-p^2 ≤ U^2)
    (both_sq : 2*s^2+b^2/2-2*p^2 ≤ U^2+V^2)
    (failure : min M (U+b/2-2) + min (M+1) (max (V+b/2) (U-b/2)) < 2*s) :
    M^2-s^2 < p^2+1 := by
  let δ := s-Real.sqrt (s^2-p^2)
  obtain ⟨d0, dsmall, deq⟩ := halfgap large
  change 0 ≤ δ at d0
  change δ ≤ 1/4 at dsmall
  change 2*s*δ-δ^2=p^2 at deq
  let z := max (V+b/2) (U-b/2)
  have Vz : V+b/2 ≤ z := le_max_left _ _
  have Uz : U-b/2 ≤ z := le_max_right _ _
  have z0 : 0≤z := by linarith
  have hs : 10≤s := by nlinarith [sq_nonneg p]
  have ub : s-δ ≤ U := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<U+(s-δ) by linarith)]
  have zb : s-δ ≤ z := by
    have a := square_mono hu (show U≤z+b/2 by linarith)
    have c := square_mono hv (show V≤z-b/2 by linarith)
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<z+(s-δ) by linarith)]
  have f1 : s≤(U+b/2-2)+1 := by linarith
  have cap : M < s+δ := by
    by_contra! hcap
    change min M (U+b/2-2)+min (M+1) z < 2*s at failure
    by_cases hf : s+δ ≤ U+b/2-2
    · have left := le_min hcap hf
      have right := le_min (show s-δ≤M+1 by linarith) zb
      linarith
    · have ulo : -1≤U-s := by linarith
      have uhi : U-s≤1 := by linarith
      have usq : (U-s)^2≤1 := by
        nlinarith [mul_nonneg (show 0≤1-(U-s) by linarith) (show 0≤1+(U-s) by linarith)]
      have uv : 2*s-1≤U+V := by
        by_contra! hc
        have pos := mul_pos (show 0<2*s-1-U-V by linarith) (show 0<2*s-1-U+V by linarith)
        nlinarith [sq_nonneg b]
      have add : 2*s ≤ (U+b/2-2)+z := by linarith
      rw [min_eq_right (show U+b/2-2≤M by linarith)] at failure
      rcases le_total (M+1) z with h | h
      · rw [min_eq_left h] at failure
        linarith
      · rw [min_eq_right h] at failure
        linarith
  have msq := mul_pos (sub_pos.mpr cap) (show 0<s+δ+M by linarith)
  have dsq := square_mono d0 dsmall
  nlinarith

/-- Integer areas and the original two individual history estimates. -/
theorem mixed_deficit_integer {t T p M : ℕ} {b a U V : ℝ}
    (hb : 3≤b) (ha : 0≤a) (hu : 0≤U) (hv : 0≤V)
    (large : 4*(p:ℝ)^2+10 ≤ Real.sqrt ((t:ℝ)*T))
    (hm : Real.sqrt ((t:ℝ)*T) ≤ M)
    (uq : (t:ℝ)*T+t*a+b^2/4-(p:ℝ)^2 ≤ U^2)
    (vq : (t:ℝ)*T-t*a+b^2/4-(p:ℝ)^2 ≤ V^2)
    (failure : min (M:ℝ) (U+b/2-2) + min ((M:ℝ)+1) (max (V+b/2) (U-b/2)) <
      2*Real.sqrt ((t:ℝ)*T)) : M^2 ≤ t*T+p^2 := by
  have hs := Real.sq_sqrt (show 0≤(t:ℝ)*T by positivity)
  have h := mixed_deficit_real (p:=(p:ℝ)) hb large hu hv hm
    (by nlinarith [mul_nonneg (Nat.cast_nonneg t) ha, sq_nonneg b])
    (by nlinarith) failure
  rw [hs] at h
  have hreal : (M:ℝ)^2 < (t:ℝ)*T+(p:ℝ)^2+1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hreal)

/-- The cubic triangle-count condition supplies the required mixed-area scale. -/
theorem cubic_scale {t T : ℝ} (ht : 0 ≤ t) (hc : t ^ 3 ≤ T) :
    t ^ 2 ≤ Real.sqrt (t * T) := by
  have hT : 0 ≤ T := le_trans (pow_nonneg ht 3) hc
  have hprod := mul_le_mul_of_nonneg_left hc ht
  nlinarith [Real.sq_sqrt (mul_nonneg ht hT), Real.sqrt_nonneg (t * T),
    sq_nonneg t, sq_nonneg (t ^ 2 - Real.sqrt (t * T))]

/-- Reserve after paying for the supporting lines and two bounds on missing sites. -/
theorem wall_reserve {p b t : ℝ} (hp : 0 < p) (hb : 3 ≤ b) (ht : t = b + 2*p) :
    3 < t - p*(t+1)/t - 2*p^2/t := by
  have htpos : 0 < t := by linarith
  field_simp [htpos.ne']
  nlinarith [mul_pos hp (show 0 < b-1 by linarith),
    mul_nonneg (show 0 ≤ b-3 by linarith) htpos.le]

#print axioms cubic_scale
#print axioms wall_reserve
#print axioms mixed_deficit_real
#print axioms mixed_deficit_integer

end PlanarTriangulation.FixedSummand
