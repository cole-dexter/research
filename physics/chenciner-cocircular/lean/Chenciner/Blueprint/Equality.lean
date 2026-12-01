/- Blueprint §G: the equality case (paper, Sections 8–9), restructured through exponential
sums.  Statements only, except the final assembly `mainTheorem`, which is proved *from the
sorried lemmas* to validate the contract. -/
import Chenciner.Blueprint.Mixed
import Chenciner.Blueprint.Geometry
import Chenciner.Quadrature.Corollaries

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner

variable {n : ℕ} (c : NormCfg n)

/-- **G1a.** The exponential sum of the left source is `P(s) / (e^{sL} - 1)` and is bounded by
that of the unit lattice (B11 with `d = 1`): `P(s) (e^s - 1) ≤ e^{sL} - 1`. -/
theorem NormCfg.expSum_le {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) ≤ Real.exp (s * c.L) - 1 := by
  sorry

/-- **G1b.** Tonelli: `𝓛_A = ∫ w p_A · P(s)/(e^{sL} - 1) ds`. -/
theorem NormCfg.Lsum_AK_eq_integral :
    c.Lsum (AK c.L)
      = ∫ s in Ioi (0 : ℝ), wL c.L s * pA s * (c.expSum s / (Real.exp (s * c.L) - 1)) := by
  sorry

/-- **G1c.** Tonelli for the lattice: `∑_{j ≥ 1} A(j) = ∫ w p_A / (e^s - 1) ds`. -/
theorem tsum_AK_eq_integral {L : ℝ} (hL : 0 < L) :
    ∑' j : ℕ, AK L ((j : ℝ) + 1) = ∫ s in Ioi (0 : ℝ), wL L s * pA s * (1 / (Real.exp s - 1)) := by
  sorry

/-- **G2a.** Lemma 1 for the positive kernels `A` (left, `d = 1`) and `B` (right, `d = b = 1`). -/
theorem NormCfg.Lsum_AK_le_tsum : c.Lsum (AK c.L) ≤ ∑' j : ℕ, AK c.L ((j : ℝ) + 1) := by
  obtain ⟨hconv, hanti, hnn⟩ := AK_shape c.L_pos
  obtain ⟨hsum, -, -⟩ := tsum_AK_add_BK c.L_pos
  have hsub : Ici (1 : ℝ) ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr one_pos
  have h := (quadrature_tsum one_pos c.sepSource_left (hconv.subset hsub (convex_Ici _))
    (hanti.mono hsub) (fun x hx => hnn x (lt_of_lt_of_le one_pos hx))
    (by simpa using hsum)).2
  simpa [NormCfg.Lsum] using h

theorem NormCfg.Rsum_BK_le_tsum (hb : c.b = 1) :
    c.Rsum (BK c.L) ≤ ∑' j : ℕ, BK c.L ((j : ℝ) + 1) := by
  obtain ⟨hconv, hanti, hnn⟩ := BK_shape c.L_pos
  obtain ⟨-, hsum, -⟩ := tsum_AK_add_BK c.L_pos
  have hsub : Ici (1 : ℝ) ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr one_pos
  have hsrc := c.sepSource_right
  rw [hb] at hsrc
  have h := (quadrature_tsum one_pos hsrc (hconv.subset hsub (convex_Ici _))
    (hanti.mono hsub) (fun x hx => hnn x (lt_of_lt_of_le one_pos hx))
    (by simpa using hsum)).2
  simpa [NormCfg.Rsum] using h

/-- **G2.** At `b = 1` both quadrature bounds of Section 8 are equalities (paper (42)). -/
theorem NormCfg.Lsum_AK_eq (hb : c.b = 1) : c.Lsum (AK c.L) = ∑' j : ℕ, AK c.L ((j : ℝ) + 1) := by
  have h1 := c.balance_AB
  rw [hb, sub_self, zero_mul, add_zero] at h1
  obtain ⟨-, -, h2⟩ := tsum_AK_add_BK (L := c.L) (by linarith [c.two_lt_L])
  have h3 := c.Lsum_AK_le_tsum
  have h4 := c.Rsum_BK_le_tsum hb
  linarith

/-- **G3.** Hence the exponential sums agree for every `s > 0`:
`P(s) (e^s - 1) = e^{sL} - 1`. -/
theorem NormCfg.expSum_eq (hb : c.b = 1) {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) = Real.exp (s * c.L) - 1 := by
  sorry

/-- **G4.** Uniqueness of finite exponential sums on `(0, ∞)`. -/
theorem exp_sum_unique (F : Finset ℝ) (a : ℝ → ℝ)
    (h : ∀ s : ℝ, 0 < s → ∑ y ∈ F, a y * Real.exp (s * y) = 0) : ∀ y ∈ F, a y = 0 := by
  sorry

/-- **G5.** A finite positive measure `∑ q_i δ_{x_i}` on `[0, L)` with
`P(s)(e^s - 1) = e^{sL} - 1` is the counting measure on `{0, 1, …, L-1}`, and `L = n`. -/
theorem NormCfg.lattice_of_expSum_eq
    (h : ∀ s : ℝ, 0 < s → c.expSum s * (Real.exp s - 1) = Real.exp (s * c.L) - 1) :
    c.L = n ∧ (∀ i, c.q i = 1) ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i, c.x (σ i) = (i : ℝ) := by
  sorry

/-- **G6. Core theorem**: a normalised configuration is the unit lattice of period `n`. -/
theorem NormCfg.core :
    c.L = n ∧ (∀ i, c.q i = 1) ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i, c.x (σ i) = (i : ℝ) :=
  c.lattice_of_expSum_eq fun _ hs => c.expSum_eq c.b_eq_one hs

/-- **Main theorem**, assembled from the blueprint lemmas (which still contain `sorry`). -/
theorem mainTheorem_skeleton : MainTheorem := by
  intro n z m lam h
  rcases Nat.lt_or_ge n 3 with hn | hn
  · exact main_small (by omega) h
  have key : ∀ (z' : Fin n → ℂ) (c : NormCfg n) (w : ℂ) (a : ℝ), ‖w‖ = 1 →
      (∀ i, m i = a * c.q i) →
      (∀ i, z' i = w * Complex.exp (2 * Real.pi * Complex.I * (c.x i : ℂ) / (c.L : ℂ))) →
      IsRegularEqual z' m := by
    intro z' c w a hw hm hz
    obtain ⟨hL, hq, σ, hσ⟩ := c.core
    refine ⟨fun i j => by rw [hm i, hm j, hq i, hq j], w, σ, hw, fun i => ?_⟩
    rw [hz (σ i), hσ i, hL]
    push_cast
    rfl
  obtain ⟨c, w, a, hw, -, hm, hz | hz⟩ := exists_normCfg hn h
  · exact key z c w a hw hm hz
  · exact isRegularEqual_conj (key _ c w a hw hm hz)

end Chenciner
