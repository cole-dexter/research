import Mathlib

/-!
# Initial offsets in the star reunion problem

Supporting lemmas for the finite construction in MathOverflow 402126.
They cover exact-speed travel, a preliminary interception and relocation,
the finite correction in each residue class, and the scale needed to absorb it.
The construction of the ideal schedule is separate.
-/

namespace StarOffsets

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A chord within the speed budget can be traversed in the allotted time
by moving at speed g and reversing once. The supplied unit vector lets us
handle a zero chord as well. -/
lemma exact_speed (u : E) (hu : ‖u‖ = 1) {g t : ℝ} (hg : 0 < g) (x : E)
    (hx : ‖x‖ ≤ g*t) :
    ∃ (a b : ℝ) (v : E), 0 ≤ a ∧ 0 ≤ b ∧ a+b = t ∧ ‖v‖ = g ∧
      a • v + b • (-v) = x := by
  obtain ⟨w,hw,hxw⟩ : ∃ w : E, ‖w‖ = 1 ∧ ‖x‖ • w = x := by
    by_cases h : x = 0
    · exact ⟨u,hu,by simp [h]⟩
    · have hn := norm_pos_iff.mpr h
      refine ⟨‖x‖⁻¹ • x, ?_, smul_inv_smul₀ hn.ne' _⟩
      rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hb : ‖x‖ / g ≤ t := (div_le_iff₀ hg).mpr (by linarith)
  have hn : 0 ≤ ‖x‖ / g := by positivity
  refine ⟨(t+‖x‖/g)/2, (t-‖x‖/g)/2, g • w, by linarith, by linarith, by ring, ?_, ?_⟩
  · rw [norm_smul_of_nonneg hg.le, hw, mul_one]
  · rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul,
      show ((t+‖x‖/g)/2-(t-‖x‖/g)/2)*g = ‖x‖ by field_simp; ring, hxw]

/-- From position G at time t, intercept a star on the line p+s v, then
carry it to the line s v. Once released it stays on that line. -/
lemma relocate (G p v : E) (hv : ‖v‖ = 1) (t : ℝ) {g : ℝ} (hg : 1 < g) :
    ∃ h k : ℝ, 0 < h ∧ 0 < k ∧
      ‖p + (t+h) • v - G‖ ≤ g*h ∧
      ‖(t+h+k) • v - (p + (t+h) • v)‖ ≤ g*k := by
  have hg' : 0 < g-1 := by linarith
  have budget (x : E) : ∃ h : ℝ, 0 < h ∧ ‖x + h • v‖ ≤ g*h := by
    let h := (‖x‖+1)/(g-1)
    have hh : 0 < h := by unfold h; positivity
    have he : h*(g-1) = ‖x‖+1 := div_mul_cancel₀ _ hg'.ne'
    refine ⟨h,hh,(norm_add_le _ _).trans ?_⟩
    rw [norm_smul_of_nonneg hh.le, hv]
    linarith
  obtain ⟨h,hh,hh'⟩ := budget (p + t • v - G)
  obtain ⟨k,hk,hk'⟩ := budget (-p)
  refine ⟨h,k,hh,hk,?_,?_⟩
  · rwa [show p + (t+h) • v - G = p + t • v - G + h • v by rw [add_smul]; abel]
  · rwa [show (t+h+k) • v - (p + (t+h) • v) = -p + k • v by rw [add_smul]; abel]

/-- The time correction on contact r+kL is c (min(k,L)-L) with c=t₀/(L+1). -/
def delay (L : ℕ) (c : ℝ) (k : ℕ) : ℝ := c * ((min k L : ℕ) - (L : ℝ))

/-- The first value of f gives the position correction at contact r.
The increments propagate it by the free velocity of the released star.
After L increments every residue has the same correction, with no symmetry
assumption on the vectors. -/
lemma common_correction (L r : ℕ) (c : ℝ) (v : ZMod (L+1) → E) (f : ℕ → E)
    (h0 : f 0 = c • v r)
    (hstep : ∀ k, f (k+1) = f k + (delay L c (k+1) - delay L c k) •
      v ((r : ZMod (L+1)) + k * (L : ZMod (L+1)) - 1))
    (k : ℕ) (hk : L ≤ k) :
    delay L c k = 0 ∧ f k = c • ∑ i, v i := by
  have hl : (L : ZMod (L+1)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simp
  have hp (i : ℕ) (hi : i ≤ L) :
      f i = c • ∑ j ∈ range (i+1), v ((r : ZMod (L+1)) - j) := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have hd : delay L c (i+1) - delay L c i = c := by
        simp only [delay, min_eq_left hi, min_eq_left (show i ≤ L by omega), Nat.cast_add,
          Nat.cast_one]
        ring
      rw [hstep,hd,ih (by omega),sum_range_succ _ (i+1),smul_add,hl]
      push_cast
      ring_nf
  have hs : ∑ j ∈ range (L+1), v ((r : ZMod (L+1)) - j) = ∑ i, v i := by
    refine sum_bij (fun j _ => (r : ZMod (L+1)) - j) (by simp) ?_ ?_ (by simp)
    · intro a ha b hb hab
      have hval := congrArg ZMod.val (show (a : ZMod (L+1)) = b by simpa using hab)
      rwa [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] at hval
    · intro b _
      refine ⟨((r : ZMod (L+1))-b).val,mem_range.mpr (ZMod.val_lt _),?_⟩
      rw [ZMod.natCast_zmod_val, sub_sub_cancel]
  have hz (j : ℕ) (hj : L ≤ j) : delay L c j = 0 := by simp [delay,min_eq_right hj]
  refine ⟨hz k hk,?_⟩
  induction k, hk using Nat.le_induction with
  | base => rw [hp L le_rfl,hs]
  | succ j hj ih => rw [hstep,hz _ hj,hz _ (by omega),sub_zero,zero_smul,add_zero,ih]

/-- A single scale absorbs all time and displacement corrections. -/
lemma scale_schedule {ι : Type*} [Finite ι] (g : ℝ) (hg : 0 < g)
    (d b : ι → ℝ) (w e : ι → E) (slack : ∀ i, ‖w i‖ < g * d i) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, 0 < A * d i + b i ∧
      ‖A • w i + e i‖ < g * (A * d i + b i) := by
  let need := fun i => (‖e i‖ - g*b i) / (g*d i - ‖w i‖)
  obtain ⟨m,hm⟩ := (Set.finite_range need).bddAbove
  let A := max m 0 + 1
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,fun i => ?_⟩
  have h : need i < A :=
    (hm (Set.mem_range_self i)).trans_lt ((le_max_left m 0).trans_lt (by unfold A; linarith))
  have hx := (div_lt_iff₀ (sub_pos.mpr (slack i))).mp h
  have he : ‖A • w i + e i‖ < g * (A * d i + b i) := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul_of_nonneg ha.le]
    linarith
  exact ⟨pos_of_mul_pos_right ((norm_nonneg _).trans_lt he) hg.le,he⟩

end StarOffsets
