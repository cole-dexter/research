/-
The lattice sum of a triangle kernel, `W x = ∑_{j ≥ 0} (x - j)_+`, and its two scaling
monotonicities.  These are the triangle-kernel cases of the monotonicity of `V(t,s)` and `R(t,s)`
in Lemma 1 of the paper: for the kernel `u ↦ (z - u)_+`,
`V(t,s) = s² W((z-t)/s)` and `R(t,s) = s² W((z-t)/s - 1)`.
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Finset

namespace Chenciner

/-- `Wpoly N x = ∑_{j < N} (x - j) = N x - N (N-1)/2`. -/
noncomputable def Wpoly (N : ℕ) (x : ℝ) : ℝ := N * x - N * (N - 1) / 2

/-- `W x = ∑_{j ≥ 0} (x - j)_+`, in closed form. -/
noncomputable def W (x : ℝ) : ℝ := Wpoly ⌈x⌉₊ x

theorem Wpoly_le_Wpoly (M N : ℕ) {x : ℝ} (h1 : (N : ℝ) - 1 ≤ x) (h2 : x ≤ N) :
    Wpoly M x ≤ Wpoly N x := by
  have key : Wpoly N x - Wpoly M x = ((N : ℝ) - M) * (x - ((M : ℝ) + N - 1) / 2) := by
    unfold Wpoly; ring
  rcases lt_trichotomy M N with h | h | h
  · have hc : (M : ℝ) + 1 ≤ N := by exact_mod_cast h
    have : 0 ≤ ((N : ℝ) - M) * (x - ((M : ℝ) + N - 1) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · subst h; exact le_rfl
  · have hc : (N : ℝ) + 1 ≤ M := by exact_mod_cast h
    have : 0 ≤ ((M : ℝ) - N) * (((M : ℝ) + N - 1) / 2 - x) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

theorem W_of_nonpos {x : ℝ} (hx : x ≤ 0) : W x = 0 := by
  unfold W; rw [Nat.ceil_eq_zero.mpr hx]; simp [Wpoly]

theorem W_eq_Wpoly (N : ℕ) {x : ℝ} (h1 : (N : ℝ) - 1 ≤ x) (h2 : x ≤ N) : W x = Wpoly N x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [W_of_nonpos hx]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp [Wpoly]
    · have hN : (1 : ℝ) ≤ N := by exact_mod_cast h
      have hN1 : (N : ℝ) = 1 := by linarith
      have hx0 : x = 0 := by linarith
      simp [Wpoly, hN1, hx0]
  · refine le_antisymm (Wpoly_le_Wpoly _ N h1 h2) ?_
    unfold W
    exact Wpoly_le_Wpoly N _ (by linarith [Nat.ceil_lt_add_one hx.le]) (Nat.le_ceil x)

theorem Wpoly_le_W (M : ℕ) (x : ℝ) : Wpoly M x ≤ W x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [W_of_nonpos hx]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have key : Wpoly M x = M * x - M * (M - 1) / 2 := rfl
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp [Wpoly]
    · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h
      nlinarith [mul_nonneg hM (neg_nonneg.mpr hx), mul_nonneg hM (sub_nonneg.mpr hM1)]
  · unfold W
    exact Wpoly_le_Wpoly M _ (by linarith [Nat.ceil_lt_add_one hx.le]) (Nat.le_ceil x)

theorem W_nonneg (x : ℝ) : 0 ≤ W x := by
  have := Wpoly_le_W 0 x
  simpa [Wpoly] using this

theorem max_le_W (x : ℝ) : max x 0 ≤ W x := by
  refine max_le ?_ (W_nonneg x)
  have := Wpoly_le_W 1 x
  simpa [Wpoly] using this

/-- `W x = x_+ + W (x - 1)`: peeling off the `j = 0` term. -/
theorem W_step (x : ℝ) : W x = max x 0 + W (x - 1) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [W_of_nonpos hx, W_of_nonpos (by linarith), max_eq_right hx]; simp
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, ⌈x⌉₊ = K + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
    have h1 : ((K : ℝ) + 1) - 1 < x := by
      have := Nat.ceil_lt_add_one hx.le; rw [hK] at this; push_cast at this; linarith
    have h2 : x ≤ (K : ℝ) + 1 := by
      have := Nat.le_ceil x; rw [hK] at this; push_cast at this; exact this
    rw [W_eq_Wpoly (K + 1) (by push_cast; linarith) (by push_cast; linarith),
      W_eq_Wpoly K (by linarith) (by linarith), max_eq_left hx.le]
    unfold Wpoly; push_cast; ring

/-- `W` is the (finite) lattice sum of positive parts. -/
theorem W_eq_sum (N : ℕ) : ∀ {x : ℝ}, x ≤ N → W x = ∑ j ∈ range N, max (x - j) 0 := by
  induction N with
  | zero => intro x hx; simp [W_of_nonpos (by simpa using hx)]
  | succ N ih =>
    intro x hx
    push_cast at hx
    rw [W_step, ih (x := x - 1) (by linarith), Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring_nf

/-- Gluing monotonicity on the unit intervals `[N, N+1]` to monotonicity on `(0, ∞)`. -/
theorem le_of_pieces {h : ℝ → ℝ}
    (H : ∀ (N : ℕ) (x y : ℝ), (N : ℝ) ≤ x → x ≤ y → y ≤ N + 1 → 0 < x → h x ≤ h y)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : h x ≤ h y := by
  have claim : ∀ k : ℕ, ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ (⌊x⌋₊ : ℝ) + 1 + k → h x ≤ h y := by
    intro k
    induction k with
    | zero =>
      intro x y hx hxy hy
      exact H ⌊x⌋₊ x y (Nat.floor_le hx.le) hxy (by simpa using hy) hx
    | succ k ih =>
      intro x y hx hxy hy
      rcases le_or_gt y ((⌊x⌋₊ : ℝ) + 1 + k) with hy' | hy'
      · exact ih x y hx hxy hy'
      · have hxM : x ≤ ((⌊x⌋₊ + 1 + k : ℕ) : ℝ) := by
          push_cast
          have := Nat.lt_floor_add_one x
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        have h1 : h x ≤ h ((⌊x⌋₊ + 1 + k : ℕ) : ℝ) :=
          ih x _ hx hxM (by push_cast; exact le_rfl)
        have h2 : h ((⌊x⌋₊ + 1 + k : ℕ) : ℝ) ≤ h y :=
          H (⌊x⌋₊ + 1 + k) _ y le_rfl (by push_cast; linarith)
            (by push_cast at hy ⊢; linarith) (lt_of_lt_of_le hx hxM)
        exact h1.trans h2
  refine claim ⌈y⌉₊ x y hx hxy ?_
  have := Nat.le_ceil y
  have h0 : (0 : ℝ) ≤ ⌊x⌋₊ := Nat.cast_nonneg _
  linarith

/-- `x ↦ W x / x²` is nonincreasing on `(0, ∞)`. -/
theorem W_div_sq_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : W y / y ^ 2 ≤ W x / x ^ 2 := by
  have := le_of_pieces (h := fun x => -(W x / x ^ 2)) ?_ hx hxy
  · simpa using this
  intro N x y hNx hxy hy hx
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  rw [neg_le_neg_iff, W_eq_Wpoly (N + 1) (by push_cast; linarith) (by push_cast; linarith),
    W_eq_Wpoly (N + 1) (by push_cast; linarith) (by push_cast; linarith),
    div_le_div_iff₀ (by positivity) (by positivity)]
  unfold Wpoly
  push_cast
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : 0 ≤ (y - x) * (((N : ℝ) + 1) * (x * (y - N) + y * (x - N))) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith)
      (add_nonneg (mul_nonneg hx.le (by linarith)) (mul_nonneg hy0.le (by linarith))))
  nlinarith [key]

/-- `x ↦ W (x - 1) / x²` is nondecreasing on `(0, ∞)`. -/
theorem W_pred_div_sq_monotone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    W (x - 1) / x ^ 2 ≤ W (y - 1) / y ^ 2 := by
  refine le_of_pieces (h := fun x => W (x - 1) / x ^ 2) ?_ hx hxy
  intro N x y hNx hxy hy hx
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  show W (x - 1) / x ^ 2 ≤ W (y - 1) / y ^ 2
  rw [W_eq_Wpoly N (by linarith) (by linarith), W_eq_Wpoly N (by linarith) (by linarith),
    div_le_div_iff₀ (by positivity) (by positivity)]
  unfold Wpoly
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : 0 ≤ (N : ℝ) * ((y - x) * (x * (N + 1 - y) + y * (N + 1 - x))) :=
    mul_nonneg hN (mul_nonneg (by linarith)
      (add_nonneg (mul_nonneg hx.le (by linarith)) (mul_nonneg hy0.le (by linarith))))
  nlinarith [key]

/-- Triangle-kernel case of "`V(t,s)` is nondecreasing in `s`" (with `a = z - t`). -/
theorem W_scale_mono (a : ℝ) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    s ^ 2 * W (a / s) ≤ s' ^ 2 * W (a / s') := by
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  rcases le_or_gt a 0 with ha | ha
  · rw [W_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha hs.le),
      W_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha hs'.le)]; simp
  · have h := W_div_sq_antitone (x := a / s') (y := a / s) (div_pos ha hs')
      (div_le_div_of_nonneg_left ha.le hs hss)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    have e1 : W (a / s) * (a / s') ^ 2 = (a ^ 2 / (s ^ 2 * s' ^ 2)) * (s ^ 2 * W (a / s)) := by
      field_simp
    have e2 : W (a / s') * (a / s) ^ 2 = (a ^ 2 / (s ^ 2 * s' ^ 2)) * (s' ^ 2 * W (a / s')) := by
      field_simp
    rw [e1, e2] at h
    exact le_of_mul_le_mul_left h (by positivity)

/-- Triangle-kernel case of "`R(t,s)` is nonincreasing in `s`" (with `a = z - t`). -/
theorem W_scale_anti (a : ℝ) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    s' ^ 2 * W (a / s' - 1) ≤ s ^ 2 * W (a / s - 1) := by
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  rcases le_or_gt a 0 with ha | ha
  · have h1 := div_nonpos_of_nonpos_of_nonneg ha hs.le
    have h2 := div_nonpos_of_nonpos_of_nonneg ha hs'.le
    rw [W_of_nonpos (x := a / s - 1) (by linarith),
      W_of_nonpos (x := a / s' - 1) (by linarith)]; simp
  · have h := W_pred_div_sq_monotone (x := a / s') (y := a / s) (div_pos ha hs')
      (div_le_div_of_nonneg_left ha.le hs hss)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    have e1 : W (a / s' - 1) * (a / s) ^ 2
        = (a ^ 2 / (s ^ 2 * s' ^ 2)) * (s' ^ 2 * W (a / s' - 1)) := by field_simp
    have e2 : W (a / s - 1) * (a / s') ^ 2
        = (a ^ 2 / (s ^ 2 * s' ^ 2)) * (s ^ 2 * W (a / s - 1)) := by field_simp
    rw [e1, e2] at h
    exact le_of_mul_le_mul_left h (by positivity)

end Chenciner
