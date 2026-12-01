/- Cole Dexter and GPT 6.2 Astra. -/
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Marginal power sums for a normalized L-shaped probability table. -/

namespace RankThreeRenyi

private lemma defect_strictMono {p b : ℝ} (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) :
    StrictMonoOn (fun x : ℝ => x^p + b^p - (x+b)^p) (Set.Ici 0) := by
  have cont := Real.continuous_rpow_const hp.le
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact ((cont.add continuous_const).sub
      (cont.comp (continuous_id.add continuous_const))).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  change 0 < x at hx
  have d₁ := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).add_const (b^p)
  have d₂ := ((hasDerivAt_id x).add_const b).rpow_const (p := p)
    (Or.inl (show x+b ≠ 0 by positivity))
  have deriv_eq : deriv (fun z : ℝ => z^p + b^p - (z+b)^p) x =
      p*x^(p-1) - p*(x+b)^(p-1) := by
    have hfn : ((fun z : ℝ => z^p + b^p) - fun z : ℝ => (id z+b)^p) =
        (fun z : ℝ => z^p + b^p - (z+b)^p) := by funext z; rfl
    rw [← hfn]
    simpa only [id_eq, one_mul] using (d₁.sub d₂).deriv
  rw [deriv_eq]
  exact sub_pos.mpr (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg hx (lt_add_of_pos_right x hb) (sub_neg.mpr hp')) hp)

theorem lShape_strict {p a b c : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (total : a+b+c = 1) :
    a^p+b^p+c^p < ((a+b)^p+c^p)*((a+c)^p+b^p) := by
  have d := defect_strictMono hp hp' hb ha (show a+c ∈ Set.Ici 0 from add_nonneg ha hc.le)
    (lt_add_of_pos_right a hc)
  change a^p + b^p - (a+b)^p < (a+c)^p + b^p - (a+c+b)^p at d
  have total' : a+c+b=1 := by linarith
  rw [total', Real.one_rpow] at d
  have row := Real.rpow_add_le_add_rpow (add_nonneg ha hb.le) hc.le hp.le hp'.le
  have col := Real.rpow_add_le_add_rpow (add_nonneg ha hc.le) hb.le hp.le hp'.le
  rw [total, Real.one_rpow] at row
  rw [total', Real.one_rpow] at col
  nlinarith only [d, mul_nonneg (sub_nonneg.mpr row) (sub_nonneg.mpr col)]

theorem lShape_le {p a b c : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (total : a+b+c = 1) :
    a^p+b^p+c^p ≤ ((a+b)^p+c^p)*((a+c)^p+b^p) := by
  rcases hb.eq_or_lt with h | hb
  · subst b
    simp_all [Real.zero_rpow hp.ne']
  rcases hc.eq_or_lt with h | hc
  · subst c
    simp_all [Real.zero_rpow hp.ne']
  exact (lShape_strict hp hp' ha hb hc total).le

theorem lShape_eq_iff {p a b c : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (total : a+b+c = 1) :
    a^p+b^p+c^p = ((a+b)^p+c^p)*((a+c)^p+b^p) ↔ b = 0 ∨ c = 0 := by
  constructor
  · intro eq
    by_contra! h
    exact (lShape_strict hp hp' ha (lt_of_le_of_ne hb h.1.symm)
      (lt_of_le_of_ne hc h.2.symm) total).ne eq
  · rintro (rfl | rfl) <;> simp_all [Real.zero_rpow hp.ne']

#print axioms lShape_strict
#print axioms lShape_le
#print axioms lShape_eq_iff

end RankThreeRenyi
