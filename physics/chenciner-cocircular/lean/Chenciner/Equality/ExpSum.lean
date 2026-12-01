/-
Blueprint G4 (uniqueness of finite exponential sums) and G5 (the lattice from the exponential-sum
identity `P(s)(e^s - 1) = e^{sL} - 1`).  Sorry-free; self-contained (uses only `Chenciner.Defs`).
-/
import Chenciner.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Exp

open scoped BigOperators Topology
open Filter

namespace Chenciner

namespace EqCase

/-- **G4.** Uniqueness of finite exponential sums on `(0, ∞)`. -/
theorem exp_sum_unique (F : Finset ℝ) (a : ℝ → ℝ)
    (h : ∀ s : ℝ, 0 < s → ∑ y ∈ F, a y * Real.exp (s * y) = 0) : ∀ y ∈ F, a y = 0 := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert M F hlt ih =>
    have hM : M ∉ F := fun hmem => lt_irrefl _ (hlt M hmem)
    have haM : a M = 0 := by
      have hlim : Tendsto (fun s : ℝ => ∑ y ∈ F, a y * Real.exp (s * (y - M))) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ y ∈ F, a y * 0 by simp]
        refine tendsto_finsetSum _ fun y hy => Tendsto.const_mul _ ?_
        have : Tendsto (fun s : ℝ => s * (y - M)) atTop atBot :=
          tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr (hlt y hy))
        exact Real.tendsto_exp_atBot.comp this
      have heq : ∀ᶠ s : ℝ in atTop, ∑ y ∈ F, a y * Real.exp (s * (y - M)) = -a M := by
        filter_upwards [eventually_gt_atTop 0] with s hs
        have h1 := h s hs
        rw [Finset.sum_insert hM] at h1
        have e : ∑ y ∈ F, a y * Real.exp (s * (y - M))
            = (∑ y ∈ F, a y * Real.exp (s * y)) * Real.exp (-(s * M)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [e, show ∑ y ∈ F, a y * Real.exp (s * y) = -(a M * Real.exp (s * M)) by linarith,
          neg_mul, mul_assoc, ← Real.exp_add]
        simp
      have := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
      linarith
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact haM
    · refine ih (fun s hs => ?_) y hy'
      have h1 := h s hs
      rw [Finset.sum_insert hM, haM, zero_mul, zero_add] at h1
      exact h1

/-- G4 for finitely supported coefficient functions. -/
theorem finsupp_exp_unique (a : ℝ →₀ ℝ)
    (h : ∀ s : ℝ, 0 < s → Finsupp.linearCombination ℝ (fun y : ℝ => Real.exp (s * y)) a = 0) :
    a = 0 := by
  ext y
  by_cases hy : y ∈ a.support
  · refine exp_sum_unique a.support a (fun s hs => ?_) y hy
    have := h s hs
    rw [Finsupp.linearCombination_apply] at this
    simpa [Finsupp.sum] using this
  · simpa using hy

variable {n : ℕ}

/-- **G5.** A finite positive measure `∑ q_i δ_{x_i}` on `[0, L)` with
`P(s)(e^s - 1) = e^{sL} - 1` is the counting measure on `{0, 1, …, L-1}`, and `L = n`. -/
theorem lattice_of_expSum_eq (c : NormCfg n)
    (h : ∀ s : ℝ, 0 < s → c.expSum s * (Real.exp s - 1) = Real.exp (s * c.L) - 1) :
    c.L = n ∧ (∀ i, c.q i = 1) ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i, c.x (σ i) = (i : ℝ) := by
  classical
  set a : ℝ →₀ ℝ :=
    (∑ i, (Finsupp.single (c.x i + 1) (c.q i) - Finsupp.single (c.x i) (c.q i)))
      - Finsupp.single c.L 1 + Finsupp.single 0 1 with ha
  have ha0 : a = 0 := by
    refine finsupp_exp_unique a fun s hs => ?_
    have h1 := h s hs
    simp only [NormCfg.expSum] at h1
    simp only [ha, map_add, map_sub, map_sum, Finsupp.linearCombination_single, smul_eq_mul,
      mul_zero, Real.exp_zero, mul_one, one_mul]
    have e : ∀ i, c.q i * Real.exp (s * (c.x i + 1)) - c.q i * Real.exp (s * c.x i)
        = c.q i * Real.exp (s * c.x i) * (Real.exp s - 1) := by
      intro i
      rw [mul_add, Real.exp_add, mul_one]; ring
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, h1]
    ring
  set μ : ℝ → ℝ := fun y => ∑ i, if c.x i = y then c.q i else 0 with hμ
  have key : ∀ y, μ (y - 1) - μ y - (if c.L = y then 1 else 0) + (if (0 : ℝ) = y then 1 else 0)
      = 0 := by
    intro y
    have h1 := DFunLike.congr_fun ha0 y
    simp only [ha, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
      Finset.sum_sub_distrib] at h1
    have e : ∑ i, (if c.x i + 1 = y then c.q i else 0) = μ (y - 1) := by
      simp only [hμ]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : c.x i + 1 = y
      · rw [if_pos hi, if_pos (by linarith)]
      · rw [if_neg hi, if_neg (fun e => hi (by linarith))]
    rw [e] at h1
    exact h1
  have hμ_zero : ∀ y, (∀ i, c.x i ≠ y) → μ y = 0 := fun y hy =>
    Finset.sum_eq_zero fun i _ => if_neg (hy i)
  have hμ_ex : ∀ y, μ y ≠ 0 → ∃ i, c.x i = y := by
    intro y hy
    by_contra hcon
    push Not at hcon
    exact hy (hμ_zero y hcon)
  have hμ_neg : ∀ y, y < 0 → μ y = 0 := fun y hy =>
    hμ_zero y fun i e => by linarith [(c.x_mem i).1]
  have hμ_big : ∀ y, c.L ≤ y → μ y = 0 := fun y hy =>
    hμ_zero y fun i e => by linarith [(c.x_mem i).2]
  have hL := c.two_lt_L
  have hμ0 : μ 0 = 1 := by
    have h1 := key 0
    rw [hμ_neg (0 - 1) (by norm_num), if_neg (by linarith : ¬c.L = 0), if_pos rfl] at h1
    linarith
  have hstep : ∀ y, y ≠ 0 → y ≠ c.L → μ y = μ (y - 1) := by
    intro y h0 hL'
    have h1 := key y
    rw [if_neg (Ne.symm hL'), if_neg (Ne.symm h0)] at h1
    linarith
  have hnat : ∀ k : ℕ, (∀ j : ℕ, j ≤ k → (j : ℝ) ≠ c.L) → μ k = 1 := by
    intro k
    induction k with
    | zero => intro _; simpa using hμ0
    | succ k ih =>
      intro hj
      rw [hstep _ (by positivity) (hj _ le_rfl)]
      push_cast
      rw [add_sub_cancel_right]
      exact ih fun j hjk => hj j (by omega)
  set N := ⌈c.L⌉₊ with hN
  have hLN : c.L = N := by
    by_contra hne
    have h1 : μ N = 1 := hnat N fun j _ hjL => hne (by rw [hN, ← hjL, Nat.ceil_natCast])
    have h2 : μ N = 0 := hμ_big _ (Nat.le_ceil _)
    linarith
  have hμk : ∀ k : ℕ, k < N → μ k = 1 := fun k hk => hnat k fun j hj hjL => by
    have h1 : (j : ℝ) = N := hjL.trans hLN
    have h2 : j = N := by exact_mod_cast h1
    omega
  have hint : ∀ y, μ y ≠ 0 → ∃ k : ℕ, k < N ∧ y = k := by
    intro y hy
    obtain ⟨i, hi⟩ := hμ_ex y hy
    have hy0 : 0 ≤ y := hi ▸ (c.x_mem i).1
    have hyL : y < c.L := hi ▸ (c.x_mem i).2
    by_contra hcon
    have hnn : ∀ k : ℕ, y ≠ k := by
      intro k e
      apply hcon
      refine ⟨k, ?_, e⟩
      have : (k : ℝ) < N := by rw [← e, ← hLN]; exact hyL
      exact_mod_cast this
    have hdesc : ∀ k : ℕ, μ y = μ (y - k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ih, hstep (y - k) (fun e => hnn k (by linarith))
          (fun e => by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)]
        congr 1; push_cast; ring
    have h1 := hdesc (⌊y⌋₊ + 1)
    rw [hμ_neg (y - ((⌊y⌋₊ + 1 : ℕ) : ℝ))
      (by have := Nat.lt_floor_add_one y; push_cast; linarith)] at h1
    exact hy h1
  have hxinj : Function.Injective c.x := by
    intro i j hij
    by_contra hne
    have h1 := c.sep i j 0 (Or.inl hne)
    rw [hij] at h1
    simp only [sub_self, Int.cast_zero, zero_mul, add_zero, abs_zero] at h1
    linarith [c.q_pos i, le_max_left (c.q i) (c.q j)]
  have hμx : ∀ i, μ (c.x i) = c.q i := by
    intro i
    simp only [hμ]
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun e => hj (hxinj e))
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
  have hxnat : ∀ i, ∃ k : ℕ, k < N ∧ c.x i = k := fun i =>
    hint _ (by rw [hμx]; exact (c.q_pos i).ne')
  have hsurj : ∀ k : ℕ, k < N → ∃ i, c.x i = k := fun k hk =>
    hμ_ex _ (by rw [hμk k hk]; exact one_ne_zero)
  have hq : ∀ i, c.q i = 1 := by
    intro i
    obtain ⟨k, hk, e⟩ := hxnat i
    rw [← hμx, e, hμk k hk]
  choose f hfN hf using hxnat
  choose g hg using hsurj
  have hNn : N = n := by
    apply le_antisymm
    · have hinj : Function.Injective (fun k : Fin N => g k k.isLt) := by
        intro a b hab
        have h1 := congrArg c.x hab
        simp only [hg] at h1
        exact Fin.ext (by exact_mod_cast h1)
      simpa using Fintype.card_le_of_injective _ hinj
    · have hinj : Function.Injective (fun i : Fin n => (⟨f i, hfN i⟩ : Fin N)) := by
        intro a b hab
        apply hxinj
        have h1 := congrArg Fin.val hab
        simp only at h1
        rw [hf a, hf b, h1]
      simpa using Fintype.card_le_of_injective _ hinj
  refine ⟨by rw [hLN, hNn], hq, ?_⟩
  have hsurj' : ∀ k : Fin n, ∃ i, c.x i = (k : ℝ) := fun k =>
    ⟨g k (by rw [hNn]; exact k.isLt), hg _ _⟩
  choose σf hσf using hsurj'
  have hσinj : Function.Injective σf := by
    intro a b hab
    have h1 := congrArg c.x hab
    rw [hσf, hσf] at h1
    exact Fin.ext (by exact_mod_cast h1)
  exact ⟨Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσinj), fun i => hσf i⟩

end EqCase

end Chenciner
