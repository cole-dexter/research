/-
Reduction of the complex central-configuration equations to the real radial and tangential
equations (paper, eq. (2)–(3)), positivity of the multiplier, and automatic centring.
-/
import Chenciner.Statement

open scoped BigOperators
open Complex

namespace Chenciner

variable {n : ℕ}

/-- For unit vectors, `Re ((z_j - z_i) * conj z_i) = -|z_j - z_i|^2 / 2` (paper, display before (2)). -/
theorem re_sub_mul_conj {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ((b - a) * (starRingEnd ℂ) a).re = -(‖b - a‖ ^ 2) / 2 := by
  have h1 : a.re * a.re + a.im * a.im = 1 := by
    have := Complex.sq_norm a; rw [ha, Complex.normSq_apply] at this; linarith
  have h2 : b.re * b.re + b.im * b.im = 1 := by
    have := Complex.sq_norm b; rw [hb, Complex.normSq_apply] at this; linarith
  have h3 : ‖b - a‖ ^ 2 = (b.re - a.re) * (b.re - a.re) + (b.im - a.im) * (b.im - a.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  rw [h3]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith

/-- The CC equation at body `i`, multiplied by `conj (z i)`. -/
theorem cc_mul_conj {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i,
        ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * ((z j - z i) * (starRingEnd ℂ) (z i)) = -(lam : ℂ) := by
  obtain ⟨hz, -, -, hcc⟩ := h
  have h1 : z i * (starRingEnd ℂ) (z i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]; simp
  have := congrArg (fun w => w * (starRingEnd ℂ) (z i)) (hcc i)
  simp only [Finset.sum_mul] at this
  rw [mul_assoc, h1, mul_one] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Radial equation** (paper (3), `Kp = c·1`): `∑_{j≠i} m_j / |z_j - z_i| = 2 lam`. -/
theorem radial_eq {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, m j / ‖z j - z i‖ = 2 * lam := by
  have key := congrArg Complex.re (cc_mul_conj h i)
  obtain ⟨hz, hinj, -, -⟩ := h
  rw [Complex.re_sum] at key
  simp only [Complex.neg_re, Complex.ofReal_re] at key
  have : ∀ j ∈ Finset.univ.erase i,
      (((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * ((z j - z i) * (starRingEnd ℂ) (z i))).re
        = -(1 / 2) * (m j / ‖z j - z i‖) := by
    intro j hj
    have hne : z j - z i ≠ 0 := sub_ne_zero.mpr fun e => (Finset.ne_of_mem_erase hj) (hinj e)
    have hpos : 0 < ‖z j - z i‖ := norm_pos_iff.mpr hne
    rw [Complex.re_ofReal_mul, re_sub_mul_conj (hz i) (hz j)]
    field_simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum] at key
  linarith

/-- **Tangential equation** (paper (3), `Ω p = 0`):
`∑_{j≠i} m_j Im(z_j conj z_i) / |z_j - z_i|^3 = 0`.  Here `Im (z_j conj z_i) = sin (θ_j - θ_i)`. -/
theorem tangential_eq {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, m j / ‖z j - z i‖ ^ 3 * (z j * (starRingEnd ℂ) (z i)).im = 0 := by
  have key := congrArg Complex.im (cc_mul_conj h i)
  obtain ⟨hz, -, -, -⟩ := h
  rw [Complex.im_sum] at key
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero] at key
  rw [← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_ofReal_mul]
  congr 1
  have h1 : z i * (starRingEnd ℂ) (z i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]; simp
  rw [sub_mul, h1]; simp

/-- For at least two bodies the multiplier is positive (paper: "positivity of `c`"). -/
theorem lam_pos {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) (hn : 2 ≤ n) :
    0 < lam := by
  have i : Fin n := ⟨0, by omega⟩
  have hrad := radial_eq h i
  obtain ⟨-, hinj, hm, -⟩ := h
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  have : 0 < ∑ j ∈ Finset.univ.erase i, m j / ‖z j - z i‖ := by
    refine Finset.sum_pos (fun j hj => ?_) hne
    have hne : z j - z i ≠ 0 := sub_ne_zero.mpr fun e => (Finset.ne_of_mem_erase hj) (hinj e)
    exact div_pos (hm j) (norm_pos_iff.mpr hne)
  linarith

/-- Pairwise cancellation of the forces: `lam • ∑ m_i z_i = 0`. -/
theorem lam_mul_centre {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) :
    (lam : ℂ) * ∑ i, (m i : ℂ) * z i = 0 := by
  obtain ⟨-, -, -, hcc⟩ := h
  have h1 : ∑ i, (m i : ℂ) * (∑ j ∈ Finset.univ.erase i,
      ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)) = -((lam : ℂ) * ∑ i, (m i : ℂ) * z i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hcc i]; ring
  have h2 : ∑ i, (m i : ℂ) * (∑ j ∈ Finset.univ.erase i,
      ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)) = 0 := by
    set F : Fin n → Fin n → ℂ := fun i j =>
      if j = i then 0 else (m i : ℂ) * (((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)) with hF
    have e1 : ∀ i, (m i : ℂ) * (∑ j ∈ Finset.univ.erase i,
        ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i)) = ∑ j, F i j := by
      intro i
      rw [Finset.mul_sum, ← Finset.sum_erase Finset.univ (show F i i = 0 by simp [hF])]
      exact Finset.sum_congr rfl fun j hj => by simp [hF, Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl fun i _ => e1 i]
    have anti : ∀ i j, F i j = -F j i := by
      intro i j
      by_cases hij : j = i
      · subst hij; simp [hF]
      · have hji : i ≠ j := fun e => hij e.symm
        simp only [hF, hij, hji, if_false]
        rw [← neg_sub (z j) (z i), norm_neg]
        push_cast
        ring
    have : ∑ i, ∑ j, F i j = -∑ i, ∑ j, F i j := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => anti j i
    have h2' : (2 : ℂ) * ∑ i, ∑ j, F i j = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
  rw [h2] at h1
  exact neg_eq_zero.mp h1.symm

/-- **Centring is automatic**: for `n ≥ 2` the centre of the circle is the centre of mass. -/
theorem centred {z : Fin n → ℂ} {m : Fin n → ℝ} {lam : ℝ} (h : IsCCC z m lam) (hn : 2 ≤ n) :
    ∑ i, (m i : ℂ) * z i = 0 := by
  have hl := lam_pos h hn
  have := lam_mul_centre h
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (by exact_mod_cast h0) hl.ne'
  · exact h0

end Chenciner
