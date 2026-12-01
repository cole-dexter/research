/-
Blueprint A11 (the regular polygon with equal masses is a centred co-circular central
configuration) and A12 (the dimensional statement follows from `MainTheorem`).  Sorry-free.
-/
import Chenciner.Geometry.Basic

open scoped BigOperators
open Complex

namespace Chenciner

namespace Geom

/-- **A12.** The dimensional statement of the paper follows from `MainTheorem`. -/
theorem paperTheorem_of_main (h : MainTheorem) : PaperTheorem := by
  intro n r m O R G lam _hn hR hG hm hinj hrad _hcm hcc
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hGc : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  set z : Fin n → ℂ := fun i => (r i - O) / R with hz
  have hr : ∀ i, r i = O + R * z i := by
    intro i; simp only [hz]; field_simp; ring
  have hccc : IsCCC z m (lam * R ^ 3 / G) := by
    refine ⟨fun i => ?_, fun i j hij => hinj ?_, hm, fun i => ?_⟩
    · simp only [hz]
      rw [norm_div, hrad i, Complex.norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
    · rw [hr i, hr j, hij]
    · have key := hcc i
      have e : ∀ j ∈ Finset.univ.erase i, ((m j / ‖r j - r i‖ ^ 3 : ℝ) : ℂ) * (r j - r i)
          = (1 / (R : ℂ) ^ 2) * (((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)) := by
        intro j _
        have e1 : r j - r i = R * (z j - z i) := by rw [hr j, hr i]; ring
        rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        by_cases hx : ‖z j - z i‖ = 0
        · rw [norm_eq_zero.mp hx]; simp
        · have hx' : ((‖z j - z i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
          push_cast
          field_simp
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum] at key
      have e2 : r i - O = R * z i := by rw [hr i]; ring
      rw [e2] at key
      set S := ∑ j ∈ Finset.univ.erase i, ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i) with hS
      clear_value S
      have e3 : ((lam * R ^ 3 / G : ℝ) : ℂ) = lam * R ^ 3 / G := by push_cast; ring
      rw [e3]
      field_simp at key ⊢
      linear_combination key
  obtain ⟨hmeq, w, σ, hw, hσ⟩ := h n z m _ hccc
  refine ⟨hmeq, R * w, σ, ?_, fun i => ?_⟩
  · rw [norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_one]
  · rw [hr, hσ]; ring

/-- **A11.** The converse: the equal-mass regular polygon is a centred co-circular central
configuration. -/
theorem converse : Converse := by
  rintro n z m hm ⟨hmeq, w, σ, hw, hσ⟩
  obtain _ | k := n
  · exact ⟨0, fun i => i.elim0, Function.injective_of_subsingleton _, hm, fun i => i.elim0⟩
  have hN : k + 1 ≠ 0 := Nat.succ_ne_zero k
  set ζ := exp (2 * Real.pi * I / ((k + 1 : ℕ) : ℂ)) with hζ
  have hζn : ζ ^ (k + 1) = 1 := root_pow_n hN
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hnorm : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ (k + 1) = 1 := by rw [← norm_pow, hζn, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).mp this
  set E : Fin (k + 1) → ℂ := fun a => ζ ^ (a : ℕ) with hE
  have hzE : ∀ a, z (σ a) = w * E a := by
    intro a; rw [hσ, exp_eq_pow]
  have hEnorm : ∀ a, ‖E a‖ = 1 := by
    intro a; simp only [hE]; rw [norm_pow, hnorm, one_pow]
  have hE0 : ∀ a, E a ≠ 0 := fun a => pow_ne_zero _ hζ0
  have hEsub : ∀ a b : Fin (k + 1), E a = E b * E (a - b) := by
    intro a b
    simp only [hE]
    rw [← pow_add, pow_eq_pow_mod _ hζn, pow_eq_pow_mod ((b : ℕ) + _) hζn]
    congr 1
    rw [Fin.val_sub, Nat.add_mod_mod]
    have := b.isLt
    rw [show (b : ℕ) + (k + 1 - (b : ℕ) + (a : ℕ)) = (a : ℕ) + (k + 1) by omega,
      Nat.add_mod_right]
  have hEzero : E 0 = 1 := by simp [hE]
  have hEneg : ∀ r, E (-r) = (starRingEnd ℂ) (E r) := by
    intro r
    have h1 := hEsub 0 r
    rw [hEzero, zero_sub] at h1
    have h2 : E r * (starRingEnd ℂ) (E r) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hEnorm r]; simp
    exact mul_left_cancel₀ (hE0 r) (h1.symm.trans h2.symm)
  have hEone : ∀ r : Fin (k + 1), E r = 1 → r = 0 := by
    intro r hr
    simp only [hE] at hr
    rw [hζ, ← exp_eq_pow, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN] at hr
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hr r.isLt)
  have hEinj : Function.Injective E := by
    intro a b hab
    have h1 := hEsub a b
    rw [hab] at h1
    have h2 : E (a - b) = 1 := mul_left_cancel₀ (hE0 b) (by rw [← h1, mul_one])
    exact sub_eq_zero.mp (hEone _ h2)
  -- the common force sum
  set g : Fin (k + 1) → ℂ := fun r =>
    if r = 0 then 0 else ((1 / ‖E r - 1‖ ^ 3 : ℝ) : ℂ) * (E r - 1) with hg
  set T : ℂ := ∑ r, g r with hT
  have hgconj : ∀ r, (starRingEnd ℂ) (g r) = g (-r) := by
    intro r
    simp only [hg]
    by_cases hr : r = 0
    · simp [hr]
    · rw [if_neg hr, if_neg (neg_ne_zero.mpr hr), hEneg r, map_mul, Complex.conj_ofReal, map_sub,
        map_one]
      rw [← Complex.norm_conj (E r - 1), map_sub, map_one]
  have hTconj : (starRingEnd ℂ) T = T := by
    rw [hT, map_sum, Finset.sum_congr rfl fun r _ => hgconj r]
    exact Equiv.sum_comp (Equiv.neg (Fin (k + 1))) g
  have hTre : T = ((T.re : ℝ) : ℂ) := (Complex.conj_eq_iff_real.mp hTconj).choose_spec ▸ by
    simp
  set μ := m (σ 0) with hμ
  have hmμ : ∀ j, m j = μ := fun j => hmeq j (σ 0)
  refine ⟨-(μ * T.re), fun i => ?_, ?_, hm, fun i => ?_⟩
  · rw [← σ.apply_symm_apply i, hzE, norm_mul, hw, hEnorm, one_mul]
  · intro i j hij
    have := hij
    rw [← σ.apply_symm_apply i, ← σ.apply_symm_apply j, hzE, hzE] at this
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hw; exact zero_ne_one hw
    have := hEinj (mul_left_cancel₀ hw0 this)
    simpa using congrArg σ this
  · obtain ⟨a, rfl⟩ := σ.surjective i
    rw [← Finset.filter_ne', Finset.sum_filter]
    rw [← Equiv.sum_comp σ]
    have e : ∀ l ∈ (Finset.univ : Finset (Fin (k + 1))),
        (if σ l ≠ σ a then ((m (σ l) / ‖z (σ l) - z (σ a)‖ ^ 3 : ℝ) : ℂ) * (z (σ l) - z (σ a))
          else 0) = (w * E a * μ) * g (l - a) := by
      intro l _
      by_cases hl : l = a
      · subst hl; simp [hg]
      · have hla : l - a ≠ 0 := sub_ne_zero.mpr hl
        rw [if_pos (fun h => hl (σ.injective h))]
        simp only [hg]
        rw [if_neg hla, hzE, hzE, hmμ, hEsub l a]
        have e1 : w * (E a * E (l - a)) - w * E a = w * E a * (E (l - a) - 1) := by ring
        rw [e1, norm_mul, norm_mul, hw, hEnorm, one_mul, one_mul]
        push_cast
        ring
    have hsum : ∑ l, g (l - a) = ∑ r, g r := Equiv.sum_comp (Equiv.subRight a) g
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hsum, hzE]
    conv_lhs => rw [← hT, hTre]
    push_cast
    ring

end Geom

end Chenciner
