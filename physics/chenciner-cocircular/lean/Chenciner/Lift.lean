/-
The exterior sources of a normalised configuration are separated sources in the sense of Lemma 1
(paper, Section 4: "The left distances satisfy `t ≥ 1` and `q ≤ t`; the right distances satisfy
`t ≥ b` and `q ≤ t`, by (6).  Both inherit pairwise exclusion.").
-/
import Chenciner.Defs
import Chenciner.Quadrature.Lemma1

namespace Chenciner

namespace NormCfg

variable {n : ℕ} (c : NormCfg n)

theorem L_pos : 0 < c.L := by linarith [c.two_lt_L]

theorem b_pos : 0 < c.b := c.q_pos c.i1

theorem i0_ne_i1 : c.i0 ≠ c.i1 := by
  intro h
  have h0 := c.x_i0
  have h1 := c.x_i1
  rw [h] at h0
  linarith

/-- `b ≤ 1` (paper, after (5)). -/
theorem b_le_one : c.b ≤ 1 := by
  have h := c.sep c.i0 c.i1 0 (Or.inl c.i0_ne_i1)
  rw [c.x_i0, c.x_i1, c.q_i0] at h
  have e : |(0 : ℝ) - 1 + ((0 : ℤ) : ℝ) * c.L| = 1 := by norm_num
  rw [e] at h
  exact (le_max_right _ _).trans h

theorem leftT_nonneg (p : Fin n × ℕ) : 0 ≤ c.leftT p := by
  unfold leftT
  have hm : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  have hx := (c.x_mem p.1).2
  nlinarith [mul_nonneg hm c.L_pos.le]

theorem leftT_ge (p : Fin n × ℕ) : max (c.q p.1) 1 ≤ c.leftT p := by
  have h := c.sep p.1 c.i0 (-((p.2 : ℤ) + 1)) (Or.inr (by omega))
  rw [c.x_i0, c.q_i0] at h
  have key : c.x p.1 - 0 + ((-((p.2 : ℤ) + 1) : ℤ) : ℝ) * c.L = -(c.leftT p) := by
    push_cast; unfold leftT; ring
  rwa [key, abs_neg, abs_of_nonneg (c.leftT_nonneg p)] at h

/-- The left exterior source is separated at distance `1` (paper (6)). -/
theorem sepSource_left : SepSource c.leftT c.srcQ 1 := by
  refine ⟨fun p => c.q_pos p.1, fun p => (le_max_left _ _).trans (c.leftT_ge p),
    fun p => (le_max_right _ _).trans (c.leftT_ge p), fun p p' hne => ?_⟩
  have hk : p.1 ≠ p'.1 ∨ ((p'.2 : ℤ) - p.2) ≠ 0 := by
    by_cases h1 : p.1 = p'.1
    · right
      intro h2
      exact hne (Prod.ext h1 (by omega))
    · exact Or.inl h1
  have h := c.sep p.1 p'.1 ((p'.2 : ℤ) - p.2) hk
  have key : c.leftT p - c.leftT p'
      = -(c.x p.1 - c.x p'.1 + (((p'.2 : ℤ) - p.2 : ℤ) : ℝ) * c.L) := by
    push_cast; unfold leftT; ring
  rw [key, abs_neg]
  exact h

/-- Integer shift of the right source: bodies `i0`, `i1` start one period later. -/
def epsZ (p : Fin n × ℕ) : ℤ := if p.1 = c.i0 ∨ p.1 = c.i1 then 1 else 0

theorem rightT_eq (p : Fin n × ℕ) :
    c.rightT p = c.x p.1 - 1 + (((p.2 : ℤ) + c.epsZ p : ℤ) : ℝ) * c.L := by
  unfold rightT epsZ
  split_ifs <;> push_cast <;> ring

theorem rightT_nonneg (p : Fin n × ℕ) : 0 ≤ c.rightT p := by
  have hm : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  have hL := c.two_lt_L
  have hx := (c.x_mem p.1).1
  by_cases hε : p.1 = c.i0 ∨ p.1 = c.i1
  · unfold rightT
    rw [if_pos hε]
    nlinarith [mul_nonneg hm c.L_pos.le]
  · unfold rightT
    rw [if_neg hε, add_zero]
    have hne : p.1 ≠ c.i0 := fun e => hε (Or.inl e)
    have h := c.sep p.1 c.i0 0 (Or.inl hne)
    rw [c.x_i0, c.q_i0] at h
    have e : c.x p.1 - 0 + ((0 : ℤ) : ℝ) * c.L = c.x p.1 := by push_cast; ring
    rw [e, abs_of_nonneg hx] at h
    have h1 : 1 ≤ c.x p.1 := (le_max_right _ _).trans h
    nlinarith [mul_nonneg hm c.L_pos.le]

theorem rightT_ge (p : Fin n × ℕ) : max (c.q p.1) c.b ≤ c.rightT p := by
  have hk : p.1 ≠ c.i1 ∨ ((p.2 : ℤ) + c.epsZ p) ≠ 0 := by
    by_cases h1 : p.1 = c.i1
    · right
      have : c.epsZ p = 1 := by unfold epsZ; rw [if_pos (Or.inr h1)]
      rw [this]; omega
    · exact Or.inl h1
  have h := c.sep p.1 c.i1 ((p.2 : ℤ) + c.epsZ p) hk
  rw [c.x_i1, ← c.rightT_eq p, abs_of_nonneg (c.rightT_nonneg p)] at h
  exact h

/-- The right exterior source is separated at distance `b` (paper (6)). -/
theorem sepSource_right : SepSource c.rightT c.srcQ c.b := by
  refine ⟨fun p => c.q_pos p.1, fun p => (le_max_left _ _).trans (c.rightT_ge p),
    fun p => (le_max_right _ _).trans (c.rightT_ge p), fun p p' hne => ?_⟩
  have hk : p.1 ≠ p'.1 ∨ (((p.2 : ℤ) + c.epsZ p) - ((p'.2 : ℤ) + c.epsZ p')) ≠ 0 := by
    by_cases h1 : p.1 = p'.1
    · right
      have he : c.epsZ p = c.epsZ p' := by unfold epsZ; rw [h1]
      rw [he]
      intro h2
      exact hne (Prod.ext h1 (by omega))
    · exact Or.inl h1
  have h := c.sep p.1 p'.1 (((p.2 : ℤ) + c.epsZ p) - ((p'.2 : ℤ) + c.epsZ p')) hk
  have key : c.rightT p - c.rightT p'
      = c.x p.1 - c.x p'.1
        + ((((p.2 : ℤ) + c.epsZ p) - ((p'.2 : ℤ) + c.epsZ p') : ℤ) : ℝ) * c.L := by
    rw [c.rightT_eq p, c.rightT_eq p']; push_cast; ring
  rw [key]
  exact h

end NormCfg

end Chenciner
