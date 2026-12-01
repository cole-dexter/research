/-
Blueprint A9: the arc distance on the unit circle.  Sorry-free.  The definition `Geom.arcDist`
is a copy of the skeleton's `arcDist`.
-/
import Chenciner.Geometry.Basic

open scoped BigOperators
open Complex

namespace Chenciner

namespace Geom

/-- Angular (arc-length) distance between two points of the unit circle, in `[0, π]`. -/
noncomputable def arcDist (a b : ℂ) : ℝ := |Complex.arg (b / a)|

theorem ne_zero_of_norm_one {a : ℂ} (ha : ‖a‖ = 1) : a ≠ 0 := by
  intro h0; rw [h0, norm_zero] at ha; exact zero_ne_one ha

/-- **A9a.** Every angular representative is at least the arc distance. -/
theorem arcDist_le_abs {a b : ℂ} (ha : ‖a‖ = 1) {θ : ℝ} (h : b = a * exp (θ * I)) :
    arcDist a b ≤ |θ| := by
  have ha0 : a ≠ 0 := ne_zero_of_norm_one ha
  unfold arcDist
  rw [h, mul_div_cancel_left₀ _ ha0, Complex.arg_exp_mul_I]
  by_cases hθ : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  · rw [(toIocMod_eq_self Real.two_pi_pos).mpr hθ]
  · have hm := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) θ
    have h1 : |toIocMod Real.two_pi_pos (-Real.pi) θ| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have h2 : Real.pi ≤ |θ| := by
      rw [Set.mem_Ioc, not_and_or] at hθ
      rcases hθ with h | h
      · rw [not_lt] at h
        rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith
      · rw [not_le] at h
        rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith
    linarith

theorem arcDist_le_pi (a b : ℂ) : arcDist a b ≤ Real.pi := Complex.abs_arg_le_pi _

theorem arcDist_nonneg (a b : ℂ) : 0 ≤ arcDist a b := abs_nonneg _

theorem arcDist_comm' (a b : ℂ) : arcDist a b = arcDist b a := by
  unfold arcDist
  rw [← inv_div a b, Complex.arg_inv]
  split_ifs with h
  · rw [h]
  · rw [abs_neg]

theorem arcDist_comm {a b : ℂ} (_ha : ‖a‖ = 1) (_hb : ‖b‖ = 1) : arcDist a b = arcDist b a :=
  arcDist_comm' a b

/-- The arc distance is invariant under complex conjugation. -/
theorem arcDist_conj (a b : ℂ) :
    arcDist ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) = arcDist a b := by
  unfold arcDist
  rw [← map_div₀, Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · rw [abs_neg]

theorem norm_div_of_norm_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖b / a‖ = 1 := by
  rw [norm_div, ha, hb, div_one]

theorem re_sq_of_im_zero {u : ℂ} (hu : ‖u‖ = 1) (him : u.im = 0) : u.re * u.re = 1 := by
  have := Complex.sq_norm u
  rw [hu, Complex.normSq_apply, him] at this
  linarith

theorem arcDist_pos {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) : 0 < arcDist a b := by
  have ha0 := ne_zero_of_norm_one ha
  refine lt_of_le_of_ne (arcDist_nonneg a b) fun h0 => hab ?_
  have h1 : Complex.arg (b / a) = 0 := abs_eq_zero.mp h0.symm
  obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.mp h1
  have hsq := re_sq_of_im_zero (norm_div_of_norm_one ha hb) him
  have hre1 : (b / a).re = 1 := by nlinarith
  have : b / a = 1 := Complex.ext (by simpa using hre1) (by simpa using him)
  exact ((div_eq_one_iff_eq ha0).mp this).symm

theorem eq_neg_of_arcDist_eq_pi {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : arcDist a b = Real.pi) : b = -a := by
  have ha0 := ne_zero_of_norm_one ha
  have h1 : Complex.arg (b / a) = Real.pi := by
    rcases abs_eq Real.pi_pos.le |>.mp h with h | h
    · exact h
    · exact absurd h (Complex.neg_pi_lt_arg _).ne'
  obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp h1
  have hsq := re_sq_of_im_zero (norm_div_of_norm_one ha hb) him
  have hre1 : (b / a).re = -1 := by nlinarith
  have : b / a = -1 := Complex.ext (by simpa using hre1) (by simpa using him)
  rw [div_eq_iff ha0] at this
  rw [this]; ring

/-- **A9b.** With at least three distinct points, every point has another one at arc distance
`< π`. -/
theorem exists_arcDist_lt_pi {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (i : Fin n) :
    ∃ j, j ≠ i ∧ arcDist (z i) (z j) < Real.pi := by
  have hcard : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hcard
  by_contra hcon
  push Not at hcon
  have e1 := eq_neg_of_arcDist_eq_pi (hz i) (hz j)
    (le_antisymm (arcDist_le_pi _ _) (hcon j (Finset.ne_of_mem_erase hj)))
  have e2 := eq_neg_of_arcDist_eq_pi (hz i) (hz k)
    (le_antisymm (arcDist_le_pi _ _) (hcon k (Finset.ne_of_mem_erase hk)))
  exact hjk (hinj (e1.trans e2.symm))

end Geom

end Chenciner
