/-
Blueprint A6–A9: small cases, conjugation invariance, chord/angle formulas, the rows in angles,
and the arc-distance lemmas.  Sorry-free; statements identical to
`Chenciner/Blueprint/Geometry.lean` (namespace `Chenciner.Geom` to avoid name clashes).
-/
import Chenciner.Defs
import Chenciner.Reduction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open scoped BigOperators
open Complex

namespace Chenciner

namespace Geom

/-! ### A7: conjugation -/

/-- **A7a.** The central-configuration equations are invariant under complex conjugation. -/
theorem isCCC_conj {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) :
    IsCCC (fun i => (starRingEnd ℂ) (z i)) m lam := by
  obtain ⟨hz, hinj, hm, hcc⟩ := h
  refine ⟨fun i => by simpa using hz i, fun i j hij => hinj ((starRingEnd ℂ).injective hij), hm,
    fun i => ?_⟩
  have key := congrArg (starRingEnd ℂ) (hcc i)
  rw [map_sum] at key
  simp only [map_mul, map_neg, map_sub, Complex.conj_ofReal] at key
  rw [← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, Complex.norm_conj]

/-- `exp (2π i k / n)` as a power of the primitive root. -/
theorem exp_eq_pow (n k : ℕ) :
    exp (2 * Real.pi * I * (k : ℂ) / (n : ℂ)) = exp (2 * Real.pi * I / (n : ℂ)) ^ k := by
  rw [← Complex.exp_nat_mul]; congr 1; ring

theorem root_pow_n {n : ℕ} (hn : n ≠ 0) : exp (2 * Real.pi * I / (n : ℂ)) ^ n = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

/-- **A7b.** So is the conclusion (relabel `i ↦ -i mod n`). -/
theorem isRegularEqual_conj {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ}
    (h : IsRegularEqual (fun i => (starRingEnd ℂ) (z i)) m) : IsRegularEqual z m := by
  obtain ⟨hm, w, σ, hw, hσ⟩ := h
  refine ⟨hm, (starRingEnd ℂ) w, ?_⟩
  obtain _ | k := n
  · exact ⟨σ, by simpa using hw, fun i => i.elim0⟩
  refine ⟨(Equiv.neg (Fin (k + 1))).trans σ, by simpa using hw, fun i => ?_⟩
  have h1 := congrArg (starRingEnd ℂ) (hσ (-i))
  simp only [Complex.conj_conj, map_mul] at h1
  simp only [Equiv.trans_apply, Equiv.neg_apply]
  rw [h1]
  congr 1
  set ζ := exp (2 * Real.pi * I / ((k + 1 : ℕ) : ℂ)) with hζ
  have hζn : ζ ^ (k + 1) = 1 := root_pow_n (Nat.succ_ne_zero k)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hnorm : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ (k + 1) = 1 := by rw [← norm_pow, hζn, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero k)).mp this
  have hconj : (starRingEnd ℂ) ζ = ζ⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  rw [exp_eq_pow, exp_eq_pow, ← hζ, map_pow, hconj, inv_pow]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  have hv : ((-i : Fin (k + 1)) : ℕ) = (k + 1 - (i : ℕ)) % (k + 1) := by
    rw [Fin.val_neg']
  rw [pow_eq_pow_mod _ hζn, hv, Nat.mod_add_mod]
  have : (k + 1 - (i : ℕ) + (i : ℕ)) = k + 1 := by have := i.isLt; omega
  rw [this, Nat.mod_self, pow_zero]

/-! ### A6: `n ≤ 2` -/

/-- **A6.** The cases `n ≤ 2` (trivial for `n ≤ 1`; antipodal equal masses for `n = 2`). -/
theorem main_small {n : ℕ} (hn : n ≤ 2) {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ}
    (h : IsCCC z m lam) : IsRegularEqual z m := by
  obtain _ | _ | _ | n := n
  · exact ⟨fun i => i.elim0, 1, Equiv.refl _, by simp, fun i => i.elim0⟩
  · refine ⟨fun i j => by rw [Subsingleton.elim (α := Fin 1) i j], z 0, Equiv.refl _, h.1 0,
      fun i => ?_⟩
    rw [Subsingleton.elim (α := Fin 1) i 0]; simp
  · have hc := centred h le_rfl
    obtain ⟨hz, -, hm, -⟩ := h
    rw [Fin.sum_univ_two] at hc
    have e1 : (m 0 : ℂ) * z 0 = -((m 1 : ℂ) * z 1) := by linear_combination hc
    have e2 := congrArg norm e1
    rw [norm_neg, norm_mul, norm_mul, hz 0, hz 1, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hm 0).le, Real.norm_of_nonneg (hm 1).le, mul_one, mul_one] at e2
    have hm1 : (m 1 : ℂ) ≠ 0 := by exact_mod_cast (hm 1).ne'
    have e3 : z 1 = -z 0 := by
      rw [e2] at e1
      have : (m 1 : ℂ) * (z 0 + z 1) = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hm1
      · linear_combination h0
    refine ⟨fun i j => ?_, z 0, Equiv.refl _, hz 0, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [e2]
    · fin_cases i
      · simp
      · have : (2 : ℂ) * Real.pi * I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) = Real.pi * I := by
          push_cast; ring
        show z 1 = z 0 * exp (2 * Real.pi * I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ))
        rw [this, Complex.exp_pi_mul_I, e3]; ring
  · omega

/-! ### A8: chords and the rows in angles -/

/-- **A8a.** Chord length. -/
theorem norm_exp_sub_exp (α β : ℝ) :
    ‖exp (β * I) - exp (α * I)‖ = 2 * |Real.sin ((β - α) / 2)| := by
  have h1 : exp (β * I) - exp (α * I) = exp (α * I) * (exp (I * ((β - α : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_two]

/-- **A8b.** -/
theorem im_exp_mul_conj_exp (α β : ℝ) :
    (exp (β * I) * (starRingEnd ℂ) (exp (α * I))).im = Real.sin (β - α) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : (β : ℂ) * I + (starRingEnd ℂ) ((α : ℂ) * I) = ((β - α : ℝ) : ℂ) * I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

/-- **A8c.** The radial and tangential equations in angular form (paper (7), before rescaling). -/
theorem rows_of_angles {n : ℕ} {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam)
    (w : ℂ) (hw : ‖w‖ = 1) (θ : Fin n → ℝ) (hθ : ∀ i, z i = w * exp (θ i * I)) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, m j / |Real.sin ((θ j - θ i) / 2)| = 4 * lam) ∧
    (∑ j ∈ Finset.univ.erase i, m j * Real.cos ((θ j - θ i) / 2) /
        (Real.sin ((θ j - θ i) / 2) * |Real.sin ((θ j - θ i) / 2)|) = 0) := by
  have hnorm : ∀ j, ‖z j - z i‖ = 2 * |Real.sin ((θ j - θ i) / 2)| := by
    intro j
    rw [hθ j, hθ i, ← mul_sub, norm_mul, hw, one_mul, norm_exp_sub_exp]
  have him : ∀ j, (z j * (starRingEnd ℂ) (z i)).im = Real.sin (θ j - θ i) := by
    intro j
    have hww : w * (starRingEnd ℂ) w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
    rw [hθ j, hθ i, map_mul]
    have : w * exp (θ j * I) * ((starRingEnd ℂ) w * (starRingEnd ℂ) (exp (θ i * I)))
        = (w * (starRingEnd ℂ) w) * (exp (θ j * I) * (starRingEnd ℂ) (exp (θ i * I))) := by ring
    rw [this, hww, one_mul, im_exp_mul_conj_exp]
  have hrad := radial_eq h i
  have htan := tangential_eq h i
  constructor
  · have e : ∀ j ∈ Finset.univ.erase i,
        m j / |Real.sin ((θ j - θ i) / 2)| = 2 * (m j / ‖z j - z i‖) := by
      intro j _
      rw [hnorm j]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hrad]; ring
  · have e : ∀ j ∈ Finset.univ.erase i,
        m j * Real.cos ((θ j - θ i) / 2) /
          (Real.sin ((θ j - θ i) / 2) * |Real.sin ((θ j - θ i) / 2)|)
        = 4 * (m j / ‖z j - z i‖ ^ 3 * (z j * (starRingEnd ℂ) (z i)).im) := by
      intro j _
      rw [hnorm j, him j]
      have hs2 : Real.sin (θ j - θ i)
          = 2 * Real.sin ((θ j - θ i) / 2) * Real.cos ((θ j - θ i) / 2) := by
        rw [← Real.sin_two_mul]; congr 1; ring
      rw [hs2]
      generalize Real.sin ((θ j - θ i) / 2) = s
      generalize Real.cos ((θ j - θ i) / 2) = c
      by_cases hs : s = 0
      · subst hs; simp
      have ha : |s| ≠ 0 := abs_ne_zero.mpr hs
      have e3 : (2 * |s|) ^ 3 = 8 * |s| * (s * s) := by rw [← abs_mul_abs_self s]; ring
      rw [e3]
      field_simp
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, htan, mul_zero]

end Geom

end Chenciner
