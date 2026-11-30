import OMAStatements.S_mo_24312

namespace OMA.Aux_mo_24312

open MvPowerSeries

noncomputable def a : Fin 1 → MvPowerSeries (Fin 1) (ZMod 4) := fun _ => C (2 : ZMod 4)

theorem ha : HasSubst a :=
  hasSubst_of_constantCoeff_nilpotent (fun _ => by
    simp only [a, constantCoeff_C]
    exact ⟨2, by decide⟩)

noncomputable def h : MvPowerSeries (Fin 1) (ZMod 4) →ₐ[ZMod 4] MvPowerSeries (Fin 1) (ZMod 4) :=
  substAlgHom (R := ZMod 4) ha

theorem cont : OMA.S_mo_24312.AdicContinuous (h : MvPowerSeries (Fin 1) (ZMod 4) → _) := by
  intro k
  refine ⟨2, fun f hf d _ => ?_⟩
  rw [h, coe_substAlgHom, coeff_subst ha]
  apply finsum_eq_zero_of_forall_eq_zero
  intro e
  by_cases he : Finsupp.degree e < 2
  · rw [hf e he, zero_smul]
  · have hdeg : Finsupp.degree e = e 0 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_one]
    have hp : (e.prod fun s k => (a s) ^ k) = C ((2 : ZMod 4) ^ (e 0)) := by
      rw [Finsupp.prod_pow, Fin.prod_univ_one]
      simp [a, map_pow]
    have h4 : (2 : ZMod 4) ^ (e 0) = 0 := by
      obtain ⟨t, ht⟩ : ∃ t, e 0 = t + 2 := ⟨e 0 - 2, by omega⟩
      rw [ht, pow_add]
      have : (2 : ZMod 4) ^ 2 = 0 := by decide
      rw [this, mul_zero]
    rw [hp, h4, map_zero, map_zero, smul_zero]

theorem hX : constantCoeff (h (X 0)) = (2 : ZMod 4) := by
  rw [h, substAlgHom_X]
  simp [a]

end OMA.Aux_mo_24312

open OMA.S_mo_24312 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24312.main) := by
  intro H
  have := H (ZMod 4) 1 1 OMA.Aux_mo_24312.h OMA.Aux_mo_24312.cont 0
  rw [OMA.Aux_mo_24312.hX] at this
  exact absurd this (by decide)
