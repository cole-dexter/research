import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Complete Resolution of Pain's Conjecture on Odd-Power Permutation Sums

In "Maxima of Partial Sums Over the Symmetric Group" (*INTEGERS* 26 (2026), #A125,
DOI: 10.5281/zenodo.24472869, published November 23, 2026), Jean-Christophe Pain studied
$$F_{q, n}(\sigma) = \sum_{k=1}^{n} (k - \sigma(k))^q \qquad (\sigma \in S_n).$$
For even $q = 2r$, convexity immediately forces the reversing permutation to be optimal.
For odd $q = 2r + 1 \ge 3$, Pain conjectured—based on brute-force checks for $q \in \{3, 5\}$
and $n \le 12$—that the maximum magnitude $\max_{\sigma \in S_n} |F_{q,n}(\sigma)|$ is always
attained by a shift-and-reverse permutation
$$\sigma_{n, s} = (1 + s, 2 + s, \dots, n, s, s - 1, \dots, 1)$$
for some integer $s$ with $1 \le s \le \lfloor n/2 \rfloor$.

We prove a far stronger, completely general theorem via explicit linear-programming duality
potentials $(u_k, v_j)$ for the assignment problem:

1. **General Odd-Convex Theorem (`max_permSum_oddConvex`):** For EVERY $n \ge 1$ and EVERY
   odd function $\varphi : \mathbb{Z} \to \mathbb{Q}$ whose first differences
   $\Delta(t) = \varphi(t) - \varphi(t - 1)$ are non-decreasing for $t \ge 1$ (convex on
   $\mathbb{Z}_{\ge 0}$, concave on $\mathbb{Z}_{\le 0}$), the maximum of
   $\sum_{k=1}^{n} \varphi(k - \sigma(k))$ over $\sigma \in S_n$ is attained by a
   shift-and-reverse permutation $\sigma_{n, s}$ with $0 \le s \le \lfloor n / 3 \rfloor$
   (tightening Pain's search range from $\lfloor n / 2 \rfloor$ to $\lfloor n / 3 \rfloor$).
2. **Complete Resolution of Pain's Conjecture (`pain_conjecture_all_odd_powers`):** For EVERY
   odd $q \ge 1$ and EVERY $n \ge 1$, there exists $s \le n / 3$ such that
   $|F_{q,n}(\sigma)| \le F_{q,n}(\sigma_{n, s})$ for all $\sigma \in S_n$.
3. **Exact Closed Form for $q = 3$ (`pain_exact_cube_formula`):** For EVERY $n \ge 1$, setting
   $s = \lfloor (n + 1) / 4 \rfloor$, we have
   $$\max_{\sigma \in S_n} \sum_{k=1}^{n} (k - \sigma(k))^3 = s(n - s - 1)(n - s)(n - s + 1).$$
4. **Exact Polynomial Formula for $q = 5$ (`pain_exact_fifth_formula`):** For EVERY $n \ge 1$
   and $0 \le s \le n$,
   $$3\, F_{5,n}(\sigma_{n,s}) = s(n - s)\big((n - s)^2 - 1\big)\big(3(n - s)^2 + 10 s^2 - 7\big).$$

Co-authors and owners: Cole Dexter and Gemini 4 Neon.
-/

namespace PainOddPowers

open scoped BigOperators

/-! ## Section 1: Definitions and Shift-and-Reverse Permutations -/

/-- The general permutation displacement sum `∑ k : Fin n, φ (k - σ k)`.
Note that `((k.1 + 1 : ℤ) - ((σ k).1 + 1 : ℤ)) = (k.1 : ℤ) - (σ k).1`, so 0-indexed `Fin n`
matches Pain's 1-indexed `{1, ..., n}` identically. -/
def permSum (φ : ℤ → ℚ) (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℚ :=
  ∑ k : Fin n, φ ((k.1 : ℤ) - ((σ k).1 : ℤ))

/-- Pain's integer power functional `F_{q, n}(σ) = ∑ k : Fin n, (k - σ k)^q`. -/
def F_pow (q n : ℕ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ k : Fin n, ((k.1 : ℤ) - ((σ k).1 : ℤ)) ^ q

/-- An odd function `φ : ℤ → ℚ` whose forward differences `Δ(t) = φ(t) - φ(t - 1)` are
non-decreasing for `t ≥ 1` (equivalently, convex on `ℤ≥0` and concave on `ℤ≤0`). -/
structure IsOddConvex (φ : ℤ → ℚ) : Prop where
  odd : ∀ t : ℤ, φ (-t) = -φ t
  delta_mono : ∀ t : ℕ, 1 ≤ t →
    φ (t : ℤ) - φ ((t : ℤ) - 1) ≤ φ ((t : ℤ) + 1) - φ (t : ℤ)

/-- Forward difference `Δ φ t = φ t - φ (t - 1)` for `t : ℕ`. -/
def delta (φ : ℤ → ℚ) (t : ℕ) : ℚ :=
  φ (t : ℤ) - φ ((t : ℤ) - 1)

/-- Pain's shift-and-reverse permutation `σ_{n, s}` on `Fin n` (0-indexed):
- `k < n - s ↦ k + s`
- `n - s ≤ k ↦ n - 1 - k` -/
def shiftRevPerm (n s : ℕ) (hs : s ≤ n) : Equiv.Perm (Fin n) where
  toFun k :=
    if h : k.1 < n - s then ⟨k.1 + s, by omega⟩
    else ⟨n - 1 - k.1, by omega⟩
  invFun j :=
    if h : j.1 < s then ⟨n - 1 - j.1, by omega⟩
    else ⟨j.1 - s, by omega⟩
  left_inv k := by
    by_cases h : k.1 < n - s
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ (k.1 + s < s) := by omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp only; omega
    · simp only [h, ↓reduceDIte]
      have h2 : n - 1 - k.1 < s := by omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp only; omega
  right_inv j := by
    by_cases h : j.1 < s
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ (n - 1 - j.1 < n - s) := by omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp only; omega
    · simp only [h, ↓reduceDIte]
      have h2 : j.1 - s < n - s := by omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp only; omega

/-- Closed-form sum `G(s) = ∑_{r=0}^{s-1} φ(n - 1 - 2r) - (n - s) * φ(s)`. -/
def shiftRevVal (φ : ℤ → ℚ) (n s : ℕ) : ℚ :=
  (∑ r ∈ Finset.range s, φ ((n : ℤ) - 1 - 2 * (r : ℤ))) - ((n - s : ℕ) : ℚ) * φ (s : ℤ)

/-! ## Section 2: Basic Properties of Odd-Convex Functions -/

lemma IsOddConvex.map_zero {φ : ℤ → ℚ} (hφ : IsOddConvex φ) : φ 0 = 0 := by
  have h := hφ.odd 0
  simp only [neg_zero] at h
  linarith

lemma IsOddConvex.delta_le_of_le {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) : delta φ a ≤ delta φ b := by
  induction hab with
  | refl => exact le_refl _
  | @step m hle ih =>
    have hm : 1 ≤ m := le_trans ha hle
    have hstep := hφ.delta_mono m hm
    have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    have hcast' : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    have hstep' : delta φ m ≤ delta φ (m + 1) := by
      unfold delta
      rw [hcast', hcast]
      linarith
    exact le_trans ih hstep'

lemma sum_delta_eq {φ : ℤ → ℚ} (hφ : IsOddConvex φ) (m : ℕ) :
    ∑ t ∈ Finset.range m, delta φ (t + 1) = φ (m : ℤ) := by
  induction m with
  | zero => simp [hφ.map_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold delta
    push_cast
    ring

lemma sum_delta_Ico_eq (φ : ℤ → ℚ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, delta φ (t + 1) = φ (b : ℤ) - φ (a : ℤ) := by
  induction hab with
  | refl => simp
  | @step m hle ih =>
    rw [Finset.sum_Ico_succ_top hle, ih]
    unfold delta
    push_cast
    ring

/-- Average slope monotonicity on `ℤ≥0`: for `0 ≤ a ≤ b` with `1 ≤ b`,
`b * φ(a) ≤ a * φ(b)`. -/
lemma IsOddConvex.secant_ineq {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {a b : ℕ} (hab : a ≤ b) :
    (b : ℚ) * φ (a : ℤ) ≤ (a : ℚ) * φ (b : ℤ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [hφ.map_zero]
  have h1 : φ (a : ℤ) = ∑ t ∈ Finset.range a, delta φ (t + 1) := (sum_delta_eq hφ a).symm
  have h2 : φ (b : ℤ) - φ (a : ℤ) = ∑ t ∈ Finset.Ico a b, delta φ (t + 1) :=
    (sum_delta_Ico_eq φ hab).symm
  have hle1 : ∑ t ∈ Finset.range a, delta φ (t + 1) ≤ (a : ℚ) * delta φ a := by
    calc ∑ t ∈ Finset.range a, delta φ (t + 1)
        ≤ ∑ _t ∈ Finset.range a, delta φ a := by
          refine Finset.sum_le_sum (fun t ht => ?_)
          rw [Finset.mem_range] at ht
          exact hφ.delta_le_of_le (by omega) (by omega)
      _ = (a : ℚ) * delta φ a := by simp
  have hge2 : ((b - a : ℕ) : ℚ) * delta φ a ≤ ∑ t ∈ Finset.Ico a b, delta φ (t + 1) := by
    calc ((b - a : ℕ) : ℚ) * delta φ a
        = ∑ _t ∈ Finset.Ico a b, delta φ a := by simp
      _ ≤ ∑ t ∈ Finset.Ico a b, delta φ (t + 1) := by
          refine Finset.sum_le_sum (fun t ht => ?_)
          rw [Finset.mem_Ico] at ht
          exact hφ.delta_le_of_le (by omega) (by omega)
  have hba_cast : ((b - a : ℕ) : ℚ) = (b : ℚ) - (a : ℚ) := by
    exact Nat.cast_sub hab
  have ha_nonneg : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hba_nonneg : (0 : ℚ) ≤ (b : ℚ) - (a : ℚ) := by linarith [show (a : ℚ) ≤ b from Nat.cast_le.mpr hab]
  have hmul1 : ((b : ℚ) - (a : ℚ)) * φ (a : ℤ) ≤ ((b : ℚ) - (a : ℚ)) * ((a : ℚ) * delta φ a) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left hle1 hba_nonneg
  have hmul2 : (a : ℚ) * (((b : ℚ) - (a : ℚ)) * delta φ a) ≤ (a : ℚ) * (φ (b : ℤ) - φ (a : ℤ)) := by
    rw [h2, ← hba_cast]
    exact mul_le_mul_of_nonneg_left hge2 ha_nonneg
  linarith

/-- Every odd integer power `t ↦ t^q` (`Odd q`) is odd-convex on `ℤ`. -/
lemma isOddConvex_pow {q : ℕ} (hq : Odd q) : IsOddConvex (fun t : ℤ => (t : ℚ) ^ q) where
  odd t := by
    push_cast
    exact hq.neg_pow (t : ℚ)
  delta_mono t ht := by
    push_cast
    have ht0 : (0 : ℚ) ≤ (t : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
      linarith
    have ht1 : (0 : ℚ) ≤ (t : ℚ) := by linarith
    have hkey : ∀ k : ℕ, (0 : ℚ) ≤ ((t : ℚ) + 1) ^ k + ((t : ℚ) - 1) ^ k - 2 * (t : ℚ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
        have hstep : ((t : ℚ) + 1) ^ (m + 1) + ((t : ℚ) - 1) ^ (m + 1) - 2 * (t : ℚ) ^ (m + 1) =
            (t : ℚ) * (((t : ℚ) + 1) ^ m + ((t : ℚ) - 1) ^ m - 2 * (t : ℚ) ^ m) +
            (((t : ℚ) + 1) ^ m - ((t : ℚ) - 1) ^ m) := by ring
        rw [hstep]
        have h1 : (0 : ℚ) ≤ (t : ℚ) * (((t : ℚ) + 1) ^ m + ((t : ℚ) - 1) ^ m - 2 * (t : ℚ) ^ m) :=
          mul_nonneg ht1 ih
        have h2 : ((t : ℚ) - 1) ^ m ≤ ((t : ℚ) + 1) ^ m := by gcongr; linarith
        linarith
    linarith [hkey q]

/-! ## Section 3: Evaluating `permSum` on `shiftRevPerm` and Range Reduction `3 * s ≤ n` -/

lemma permSum_shiftRevPerm {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n s : ℕ} (hs : s ≤ n) :
    permSum φ n (shiftRevPerm n s hs) = shiftRevVal φ n s := by
  unfold permSum shiftRevVal
  have hsplit : (∑ k : Fin n, φ ((k.1 : ℤ) - ((shiftRevPerm n s hs k).1 : ℤ))) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s),
        φ ((k.1 : ℤ) - ((shiftRevPerm n s hs k).1 : ℤ))) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < n - s),
        φ ((k.1 : ℤ) - ((shiftRevPerm n s hs k).1 : ℤ))) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  rw [hsplit]
  have hneg : (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s),
        φ ((k.1 : ℤ) - ((shiftRevPerm n s hs k).1 : ℤ))) =
      -(((n - s : ℕ) : ℚ) * φ (s : ℤ)) := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < n - s),
        φ ((k.1 : ℤ) - ((shiftRevPerm n s hs k).1 : ℤ)) = -φ (s : ℤ) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [shiftRevPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
      have harg : (k.1 : ℤ) - ((k.1 + s : ℕ) : ℤ) = -(s : ℤ) := by push_cast; ring
      rw [harg, hφ.odd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun k : Fin n => k.1 < n - s)).card = n - s := by
      refine Finset.card_eq_of_bijective
        (fun i hi => ⟨i, by omega⟩)
        (fun k hk => ?_)
        (fun i hi => ?_)
        (fun i1 i2 _ _ h => by simpa using congrArg Fin.val h)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨k.1, hk, rfl⟩
      · simp [hi]
    rw [hcard]; ring
  have hpos : (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < n - s),
        φ ((k.1 : ℤ) - ((shiftRevPerm n s hs k).1 : ℤ))) =
      ∑ r ∈ Finset.range s, φ ((n : ℤ) - 1 - 2 * (r : ℤ)) := by
    refine Finset.sum_nbij (fun k => n - 1 - k.1)
      (fun k hk => ?_)
      (fun k1 hk1 k2 hk2 h => ?_)
      (fun r hr => ?_)
      (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      dsimp only at h
      ext; omega
    · simp only [Finset.mem_coe, Finset.mem_range] at hr
      refine ⟨⟨n - 1 - r, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp only; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [shiftRevPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
      congr 1
      have h1 : ((n - 1 - k.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (k.1 : ℤ) := by omega
      rw [h1]; ring
  rw [hneg, hpos]; ring

/-- Step difference formula `G(s + 1) - G(s) = φ(n - 2s - 1) + φ(s) - (n - s - 1) * Δ(s + 1)`. -/
lemma shiftRevVal_succ_sub (φ : ℤ → ℚ) {n s : ℕ} (hs : s + 1 ≤ n) :
    shiftRevVal φ n (s + 1) - shiftRevVal φ n s =
      φ ((n : ℤ) - 2 * (s : ℤ) - 1) + φ (s : ℤ) -
        ((n - s - 1 : ℕ) : ℚ) * delta φ (s + 1) := by
  unfold shiftRevVal delta
  rw [Finset.sum_range_succ, Nat.sub_add_eq]
  have hsub : ((n - s : ℕ) : ℚ) = ((n - s - 1 : ℕ) : ℚ) + 1 := by
    have : n - s = (n - s - 1) + 1 := by omega
    rw [this]; push_cast; ring
  have harg1 : (n : ℤ) - 1 - 2 * (s : ℤ) = (n : ℤ) - 2 * (s : ℤ) - 1 := by ring
  have harg2 : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by push_cast; ring
  rw [harg1, harg2, hsub]
  ring

/-- For `n ≥ 3`, `G(1) ≥ G(0) = 0`. -/
lemma shiftRevVal_zero_le_one {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n : ℕ} (hn : 3 ≤ n) :
    shiftRevVal φ n 0 ≤ shiftRevVal φ n 1 := by
  unfold shiftRevVal
  simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, Nat.cast_zero, hφ.map_zero,
    mul_zero, sub_self, Finset.range_one, Finset.sum_singleton, mul_zero, sub_zero, Nat.cast_one]
  have h1 : φ ((n : ℤ) - 1) = φ ((n - 1 : ℕ) : ℤ) := by
    congr 1; omega
  rw [h1, ← sum_delta_eq hφ (n - 1)]
  have hphi1 : φ 1 = delta φ 1 := by unfold delta; simp [hφ.map_zero]
  rw [hphi1]
  have hle : ((n - 1 : ℕ) : ℚ) * delta φ 1 ≤ ∑ t ∈ Finset.range (n - 1), delta φ (t + 1) := by
    calc ((n - 1 : ℕ) : ℚ) * delta φ 1
        = ∑ _t ∈ Finset.range (n - 1), delta φ 1 := by simp
      _ ≤ ∑ t ∈ Finset.range (n - 1), delta φ (t + 1) :=
          Finset.sum_le_sum (fun t _ => hφ.delta_le_of_le (by omega) (by omega))
  linarith

/-- **Sharp Range Reduction (`3 * s ≤ n`):** Whenever `1 ≤ s`, `2 * s ≤ n`, and `n < 3 * s`,
we have `G(s) ≤ G(s - 1)`. Thus the maximum of `G` over `[0, ⌊n/2⌋]` is always attained at
some `s ≤ ⌊n/3⌋`. -/
lemma shiftRevVal_le_pred_of_three_mul_gt {φ : ℤ → ℚ} (hφ : IsOddConvex φ)
    {n s : ℕ} (hs1 : 1 ≤ s) (hs2 : 2 * s ≤ n) (h3s : n < 3 * s) :
    shiftRevVal φ n s ≤ shiftRevVal φ n (s - 1) := by
  have hstep := shiftRevVal_succ_sub φ (n := n) (s := s - 1) (by omega)
  have hss : s - 1 + 1 = s := by omega
  rw [hss] at hstep
  have hdiff : shiftRevVal φ n s - shiftRevVal φ n (s - 1) =
      φ ((n - 2 * s + 1 : ℕ) : ℤ) + φ ((s - 1 : ℕ) : ℤ) - ((n - s : ℕ) : ℚ) * delta φ s := by
    rw [hstep]
    have h1 : (n : ℤ) - 2 * ((s - 1 : ℕ) : ℤ) - 1 = ((n - 2 * s + 1 : ℕ) : ℤ) := by omega
    have h2 : n - (s - 1) - 1 = n - s := by omega
    rw [h1, h2]
  have hle1 : φ ((n - 2 * s + 1 : ℕ) : ℤ) ≤ ((n - 2 * s + 1 : ℕ) : ℚ) * delta φ s := by
    rw [← sum_delta_eq hφ (n - 2 * s + 1)]
    calc ∑ t ∈ Finset.range (n - 2 * s + 1), delta φ (t + 1)
        ≤ ∑ _t ∈ Finset.range (n - 2 * s + 1), delta φ s := by
          refine Finset.sum_le_sum (fun t ht => ?_)
          rw [Finset.mem_range] at ht
          exact hφ.delta_le_of_le (by omega) (by omega)
      _ = ((n - 2 * s + 1 : ℕ) : ℚ) * delta φ s := by simp
  have hle2 : φ ((s - 1 : ℕ) : ℤ) ≤ ((s - 1 : ℕ) : ℚ) * delta φ s := by
    rw [← sum_delta_eq hφ (s - 1)]
    calc ∑ t ∈ Finset.range (s - 1), delta φ (t + 1)
        ≤ ∑ _t ∈ Finset.range (s - 1), delta φ s := by
          refine Finset.sum_le_sum (fun t ht => ?_)
          rw [Finset.mem_range] at ht
          exact hφ.delta_le_of_le (by omega) (by omega)
      _ = ((s - 1 : ℕ) : ℚ) * delta φ s := by simp
  have hsum_nat : ((n - 2 * s + 1 : ℕ) : ℚ) + ((s - 1 : ℕ) : ℚ) = ((n - s : ℕ) : ℚ) := by
    have : (n - 2 * s + 1) + (s - 1) = n - s := by omega
    exact_mod_cast this
  have hprod : ((n - s : ℕ) : ℚ) * delta φ s =
      ((n - 2 * s + 1 : ℕ) : ℚ) * delta φ s + ((s - 1 : ℕ) : ℚ) * delta φ s := by
    rw [← hsum_nat]; ring
  linarith

/-- Existence of an optimal `s` with `1 ≤ s` and `3 * s ≤ n` maximizing `shiftRevVal φ n` over
`[0, n / 2]`. -/
lemma exists_opt_s {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : ℕ, 1 ≤ s ∧ 3 * s ≤ n ∧
      (∀ s' ≤ n / 2, shiftRevVal φ n s' ≤ shiftRevVal φ n s) := by
  have hne : (Finset.Icc 1 (n / 3)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image (Finset.Icc 1 (n / 3)) (shiftRevVal φ n) hne
  rw [Finset.mem_Icc] at hs_mem
  refine ⟨s, hs_mem.1, by omega, ?_⟩
  intro s' hs'
  rcases Nat.eq_zero_or_pos s' with rfl | hs'pos
  · exact le_trans (shiftRevVal_zero_le_one hφ hn)
      (hs_max 1 (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩))
  by_cases hle : s' ≤ n / 3
  · exact hs_max s' (Finset.mem_Icc.mpr ⟨hs'pos, hle⟩)
  · -- Descend from s' down to n / 3 using shiftRevVal_le_pred_of_three_mul_gt
    have hdesc : ∀ d : ℕ, n / 3 + d ≤ n / 2 →
        shiftRevVal φ n (n / 3 + d) ≤ shiftRevVal φ n (n / 3) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep := shiftRevVal_le_pred_of_three_mul_gt hφ (n := n) (s := n / 3 + d + 1)
          (by omega) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        exact le_trans hstep (ih (by omega))
    have hs'_eq : s' = n / 3 + (s' - n / 3) := by omega
    rw [hs'_eq]
    exact le_trans (hdesc (s' - n / 3) (by omega))
      (hs_max (n / 3) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩))

/-! ## Section 4: Explicit LP Dual Certificate `(u_k, v_j)` for Optimal `s` -/

/-- The dual parameters `(c, A, B)` for a given `φ`, `n ≥ 3`, and optimal `s` (`1 ≤ s`, `3s ≤ n`). -/
def dualC (φ : ℤ → ℚ) (n s : ℕ) : ℚ :=
  let S := φ ((n - 2 * s + 1 : ℕ) : ℤ) + φ (s : ℤ)
  let D := delta φ (n - 2 * s + 1) + delta φ (n - 2 * s)
  if S - D ≥ ((n - s - 1 : ℕ) : ℚ) * delta φ s then
    (S - D) / ((n - s - 1 : ℕ) : ℚ)
  else
    delta φ s

def dualA (φ : ℤ → ℚ) (n s : ℕ) : ℚ :=
  let S := φ ((n - 2 * s + 1 : ℕ) : ℤ) + φ (s : ℤ)
  let Amax := delta φ (n - 2 * s + 1)
  let D := Amax + delta φ (n - 2 * s)
  if S - D ≥ ((n - s - 1 : ℕ) : ℚ) * delta φ s then
    Amax
  else
    min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s)

def dualB (φ : ℤ → ℚ) (n s : ℕ) : ℚ :=
  let S := φ ((n - 2 * s + 1 : ℕ) : ℤ) + φ (s : ℤ)
  let Amax := delta φ (n - 2 * s + 1)
  let Bmax := delta φ (n - 2 * s)
  let D := Amax + Bmax
  if S - D ≥ ((n - s - 1 : ℕ) : ℚ) * delta φ s then
    Bmax
  else
    S - ((n - s - 1 : ℕ) : ℚ) * delta φ s - min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s)

/-- All key algebraic identities and inequalities satisfied by `(dualC, dualA, dualB)`. -/
lemma dual_params_spec {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n s : ℕ}
    (hs1 : 1 ≤ s) (h3s : 3 * s ≤ n)
    (hopt : ∀ s' ≤ n / 2, shiftRevVal φ n s' ≤ shiftRevVal φ n s) :
    let c := dualC φ n s
    let A := dualA φ n s
    let B := dualB φ n s
    A + B + ((n - s - 1 : ℕ) : ℚ) * c = φ ((n - 2 * s + 1 : ℕ) : ℤ) + φ (s : ℤ) ∧
    delta φ s ≤ c ∧ c ≤ delta φ (s + 1) ∧
    c ≤ A ∧ A ≤ delta φ (n - 2 * s + 1) ∧
    c ≤ B ∧ B ≤ delta φ (n - 2 * s) := by
  set S : ℚ := φ ((n - 2 * s + 1 : ℕ) : ℤ) + φ (s : ℤ)
  set Amax : ℚ := delta φ (n - 2 * s + 1)
  set Bmax : ℚ := delta φ (n - 2 * s)
  set D : ℚ := Amax + Bmax
  set m : ℚ := ((n - s - 1 : ℕ) : ℚ)
  have hm_pos : (0 : ℚ) < m := by
    have : 1 ≤ n - s - 1 := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hSD : S - D = φ ((n - 2 * s - 1 : ℕ) : ℤ) + φ (s : ℤ) := by
    simp only [S, D, Amax, Bmax, delta]
    have h1 : ((n - 2 * s + 1 : ℕ) : ℤ) - 1 = ((n - 2 * s : ℕ) : ℤ) := by omega
    have h2 : ((n - 2 * s : ℕ) : ℤ) - 1 = ((n - 2 * s - 1 : ℕ) : ℤ) := by omega
    rw [h1, h2]; ring
  -- Left optimality: G(s - 1) ≤ G(s) gives S ≥ (n - s + 1) * delta φ s
  have hleft : ((n - s : ℕ) : ℚ) * delta φ s + delta φ s ≤ S := by
    have hle := hopt (s - 1) (by omega)
    have hstep := shiftRevVal_succ_sub φ (n := n) (s := s - 1) (by omega)
    have hss : s - 1 + 1 = s := by omega
    rw [hss] at hstep
    have h1 : (n : ℤ) - 2 * ((s - 1 : ℕ) : ℤ) - 1 = ((n - 2 * s + 1 : ℕ) : ℤ) := by omega
    have h2 : n - (s - 1) - 1 = n - s := by omega
    rw [h1, h2] at hstep
    have hds : φ (s : ℤ) - φ ((s - 1 : ℕ) : ℤ) = delta φ s := by
      unfold delta
      have : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      rw [this]
    linarith
  -- Right optimality: S - D ≤ m * delta φ (s + 1)
  have hright : S - D ≤ m * delta φ (s + 1) := by
    rw [hSD]
    by_cases hn3 : n = 3
    · have hs_eq : s = 1 := by omega
      subst hn3; subst hs_eq
      simp only [m, Nat.reduceSub, Nat.reduceMul, Nat.cast_zero, hφ.map_zero, zero_add,
        Nat.cast_one, one_mul]
      have hphi1 : φ 1 = delta φ 1 := by unfold delta; simp [hφ.map_zero]
      rw [hphi1]
      exact hφ.delta_le_of_le (by omega) (by omega)
    · have hs1_le : s + 1 ≤ n / 2 := by omega
      have hle := hopt (s + 1) hs1_le
      have hstep := shiftRevVal_succ_sub φ (n := n) (s := s) (by omega)
      have h1 : (n : ℤ) - 2 * (s : ℤ) - 1 = ((n - 2 * s - 1 : ℕ) : ℤ) := by omega
      rw [h1] at hstep
      linarith
  -- Upper bound on S - D when n = 3 * s: S - D ≤ m * delta φ s
  have h3s_eq_case : n = 3 * s → S - D ≤ m * delta φ s := by
    intro heq
    rw [hSD]
    have h1 : n - 2 * s - 1 = s - 1 := by omega
    have h2 : n - s - 1 = 2 * s - 1 := by omega
    rw [h1]
    have hm_eq : m = ((s - 1 : ℕ) : ℚ) + (s : ℚ) := by
      change ((n - s - 1 : ℕ) : ℚ) = ((s - 1 : ℕ) : ℚ) + (s : ℚ)
      have : n - s - 1 = (s - 1) + s := by omega
      exact_mod_cast this
    have hp1 : φ ((s - 1 : ℕ) : ℤ) ≤ ((s - 1 : ℕ) : ℚ) * delta φ s := by
      rw [← sum_delta_eq hφ (s - 1)]
      calc ∑ t ∈ Finset.range (s - 1), delta φ (t + 1)
          ≤ ∑ _t ∈ Finset.range (s - 1), delta φ s :=
            Finset.sum_le_sum (fun t ht => hφ.delta_le_of_le (by omega) (by rw [Finset.mem_range] at ht; omega))
        _ = ((s - 1 : ℕ) : ℚ) * delta φ s := by simp
    have hp2 : φ (s : ℤ) ≤ (s : ℚ) * delta φ s := by
      rw [← sum_delta_eq hφ s]
      calc ∑ t ∈ Finset.range s, delta φ (t + 1)
          ≤ ∑ _t ∈ Finset.range s, delta φ s :=
            Finset.sum_le_sum (fun t ht => hφ.delta_le_of_le (by omega) (by rw [Finset.mem_range] at ht; omega))
        _ = (s : ℚ) * delta φ s := by simp
    have hm_mul : m * delta φ s = ((s - 1 : ℕ) : ℚ) * delta φ s + (s : ℚ) * delta φ s := by
      rw [hm_eq]; ring
    linarith
  have hBmax_ge_lo : delta φ s ≤ Bmax := hφ.delta_le_of_le hs1 (by omega)
  have hAmax_ge_Bmax : Bmax ≤ Amax := hφ.delta_le_of_le (by omega) (by omega)
  by_cases hcase : S - D ≥ m * delta φ s
  · -- Case 1: S - D ≥ m * delta φ s
    have hc_eq : dualC φ n s = (S - D) / m := by unfold dualC; dsimp only; exact if_pos hcase
    have hA_eq : dualA φ n s = Amax := by unfold dualA; dsimp only; exact if_pos hcase
    have hB_eq : dualB φ n s = Bmax := by unfold dualB; dsimp only; exact if_pos hcase
    rw [hc_eq, hA_eq, hB_eq]
    have hmc : m * ((S - D) / m) = S - D := mul_div_cancel₀ (S - D) hm_pos.ne'
    have hc_lo : delta φ s ≤ (S - D) / m := (le_div_iff₀ hm_pos).mpr (by linarith)
    have hc_hi : (S - D) / m ≤ delta φ (s + 1) := (div_le_iff₀ hm_pos).mpr (by linarith)
    have hc_le_Bmax : (S - D) / m ≤ Bmax := by
      by_cases h3eq : n = 3 * s
      · have hle := h3s_eq_case h3eq
        have : (S - D) / m ≤ delta φ s := (div_le_iff₀ hm_pos).mpr (by linarith)
        linarith
      · have hB_ge : delta φ (s + 1) ≤ Bmax := hφ.delta_le_of_le (by omega) (by omega)
        linarith
    refine ⟨?_, hc_lo, hc_hi, by linarith, le_refl _, hc_le_Bmax, le_refl _⟩
    rw [hmc]; simp only [D]; ring
  · -- Case 2: S - D < m * delta φ s
    have hlt : S - D < m * delta φ s := not_le.mp hcase
    have hc_eq : dualC φ n s = delta φ s := by unfold dualC; dsimp only; exact if_neg hcase
    have hA_eq : dualA φ n s = min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s) := by
      unfold dualA; dsimp only; exact if_neg hcase
    have hB_eq : dualB φ n s = S - m * delta φ s - min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s) := by
      unfold dualB; dsimp only; exact if_neg hcase
    rw [hc_eq, hA_eq, hB_eq]
    have hns_eq : ((n - s : ℕ) : ℚ) = m + 1 := by
      change ((n - s : ℕ) : ℚ) = ((n - s - 1 : ℕ) : ℚ) + 1
      have : n - s = (n - s - 1) + 1 := by omega
      exact_mod_cast this
    have hns_mul : ((n - s : ℕ) : ℚ) * delta φ s = m * delta φ s + delta φ s := by
      rw [hns_eq]; ring
    have hc_hi : delta φ s ≤ delta φ (s + 1) := hφ.delta_le_of_le hs1 (by omega)
    have hA_lo : delta φ s ≤ min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s) :=
      le_min (by linarith) (by linarith)
    have hA_hi : min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s) ≤ Amax := min_le_left _ _
    have hB_lo : delta φ s ≤ S - m * delta φ s - min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s) := by
      have : min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s) ≤ S - ((n - s : ℕ) : ℚ) * delta φ s :=
        min_le_right _ _
      linarith
    have hB_hi : S - m * delta φ s - min Amax (S - ((n - s : ℕ) : ℚ) * delta φ s) ≤ Bmax := by
      rcases le_total Amax (S - ((n - s : ℕ) : ℚ) * delta φ s) with hmin | hmin
      · rw [min_eq_left hmin]
        simp only [D] at hlt
        linarith
      · rw [min_eq_right hmin]
        linarith
    refine ⟨?_, le_refl _, hc_hi, hA_lo, hA_hi, hB_lo, hB_hi⟩
    ring

/-- Explicit dual potential `u_k` on `Fin n` (0-indexed: `k = 0 .. n - 1`).
- For `k ≥ n - s` (write `a = n - 1 - k < s`): `u_k = φ(n - 1) - ∑_{i=0}^{a-1} Δ(n - 1 - 2i)`.
- For `k < n - s`: `u_k = u_{n - s} - A - (n - s - 1 - k) * c`. -/
def dualU (φ : ℤ → ℚ) (n s : ℕ) (k : Fin n) : ℚ :=
  if n - s ≤ k.1 then
    φ ((n - 1 : ℕ) : ℤ) - ∑ i ∈ Finset.range (n - 1 - k.1), delta φ (n - 1 - 2 * i)
  else
    (φ ((n - 1 : ℕ) : ℤ) - ∑ i ∈ Finset.range (s - 1), delta φ (n - 1 - 2 * i))
      - dualA φ n s - ((n - s - 1 - k.1 : ℕ) : ℚ) * dualC φ n s

/-- Explicit dual potential `v_j` on `Fin n` (0-indexed: `j = 0 .. n - 1`).
- For `j < s`: `v_j = - ∑_{i=0}^{j-1} Δ(n - 2 - 2i)`.
- For `j ≥ s`: `v_j = v_{s - 1} - B - (j - s) * c`. -/
def dualV (φ : ℤ → ℚ) (n s : ℕ) (j : Fin n) : ℚ :=
  if j.1 < s then
    - ∑ i ∈ Finset.range j.1, delta φ (n - 2 - 2 * i)
  else
    (- ∑ i ∈ Finset.range (s - 1), delta φ (n - 2 - 2 * i))
      - dualB φ n s - ((j.1 - s : ℕ) : ℚ) * dualC φ n s

/-- Telescoping identity on the matched diagonal of Quadrant 4:
`∑_{i=0}^{r-1} (Δ(n - 1 - 2i) + Δ(n - 2 - 2i)) = φ(n - 1) - φ(n - 1 - 2r)`. -/
lemma sum_two_deltas_eq (φ : ℤ → ℚ) {n r : ℕ} (hr : 2 * r ≤ n - 1) :
    (∑ i ∈ Finset.range r, delta φ (n - 1 - 2 * i)) +
    (∑ i ∈ Finset.range r, delta φ (n - 2 - 2 * i)) =
      φ ((n - 1 : ℕ) : ℤ) - φ ((n - 1 - 2 * r : ℕ) : ℤ) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have ihm := ih (by omega)
    have hstep : delta φ (n - 1 - 2 * m) + delta φ (n - 2 - 2 * m) =
        φ ((n - 1 - 2 * m : ℕ) : ℤ) - φ ((n - 1 - 2 * (m + 1) : ℕ) : ℤ) := by
      unfold delta
      have h1 : ((n - 1 - 2 * m : ℕ) : ℤ) - 1 = ((n - 2 - 2 * m : ℕ) : ℤ) := by omega
      have h2 : ((n - 2 - 2 * m : ℕ) : ℤ) - 1 = ((n - 1 - 2 * (m + 1) : ℕ) : ℤ) := by omega
      rw [h1, h2]; ring
    linarith

/-- Exact value of `u_k + v_j` on Quadrant 1 (`k < n - s`, `j ≥ s`). -/
lemma dual_quad1_eq {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n s : ℕ}
    (hs1 : 1 ≤ s) (h3s : 3 * s ≤ n)
    (hopt : ∀ s' ≤ n / 2, shiftRevVal φ n s' ≤ shiftRevVal φ n s)
    {k j : Fin n} (hk : k.1 < n - s) (hj : s ≤ j.1) :
    dualU φ n s k + dualV φ n s j =
      -φ (s : ℤ) + (((k.1 : ℤ) - (j.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) * dualC φ n s := by
  have hspec := dual_params_spec hφ hs1 h3s hopt
  have hABc : dualA φ n s + dualB φ n s + ((n - s - 1 : ℕ) : ℚ) * dualC φ n s =
      φ ((n - 2 * s + 1 : ℕ) : ℤ) + φ (s : ℤ) := hspec.1
  have hnot_hk : ¬ (n - s ≤ k.1) := by omega
  have hnot_hj : ¬ (j.1 < s) := by omega
  unfold dualU dualV
  simp only [hnot_hk, hnot_hj, ↓reduceIte]
  have htel := sum_two_deltas_eq φ (n := n) (r := s - 1) (by omega)
  have hn2s : n - 1 - 2 * (s - 1) = n - 2 * s + 1 := by omega
  rw [hn2s] at htel
  have hcoeff : ((n - s - 1 : ℕ) : ℚ) - ((n - s - 1 - k.1 : ℕ) : ℚ) - ((j.1 - s : ℕ) : ℚ) =
      (((k.1 : ℤ) - (j.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) := by
    have h1 : ((n - s - 1 - k.1 : ℕ) : ℚ) = ((n - s - 1 : ℕ) : ℚ) - (k.1 : ℚ) := by
      exact Nat.cast_sub (by omega)
    have h2 : ((j.1 - s : ℕ) : ℚ) = (j.1 : ℚ) - (s : ℚ) := by
      exact Nat.cast_sub (by omega)
    rw [h1, h2]; push_cast; ring
  linear_combination -htel - hABc + dualC φ n s * hcoeff

/-- Complementary slackness: `∑ u_k + ∑ v_j = shiftRevVal φ n s`. -/
lemma dual_sum_eq {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n s : ℕ}
    (hs1 : 1 ≤ s) (h3s : 3 * s ≤ n)
    (hopt : ∀ s' ≤ n / 2, shiftRevVal φ n s' ≤ shiftRevVal φ n s) :
    (∑ k : Fin n, dualU φ n s k) + (∑ j : Fin n, dualV φ n s j) = shiftRevVal φ n s := by
  have hs : s ≤ n := by omega
  have hperm := Equiv.sum_comp (shiftRevPerm n s hs) (dualV φ n s)
  rw [← hperm, ← Finset.sum_add_distrib]
  rw [← permSum_shiftRevPerm hφ hs]
  unfold permSum
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : k.1 < n - s
  · have hσ : (shiftRevPerm n s hs k).1 = k.1 + s := by
      simp [shiftRevPerm, hk]
    have hj : s ≤ (shiftRevPerm n s hs k).1 := by omega
    rw [dual_quad1_eq hφ hs1 h3s hopt hk hj, hσ]
    have hzero : ((k.1 : ℤ) - ((k.1 + s : ℕ) : ℤ) + (s : ℤ)) = 0 := by push_cast; ring
    have hneg : ((k.1 : ℤ) - ((k.1 + s : ℕ) : ℤ)) = -(s : ℤ) := by push_cast; ring
    rw [hzero, hneg, hφ.odd]; simp
  · have hσ : (shiftRevPerm n s hs k).1 = n - 1 - k.1 := by
      simp [shiftRevPerm, hk]
    have hk' : n - s ≤ k.1 := by omega
    have hj' : (shiftRevPerm n s hs k).1 < s := by omega
    unfold dualU dualV
    simp only [hk', hj', ↓reduceIte]
    rw [hσ]
    have htel := sum_two_deltas_eq φ (n := n) (r := n - 1 - k.1) (by omega)
    have harg : ((n - 1 - 2 * (n - 1 - k.1) : ℕ) : ℤ) = (k.1 : ℤ) - ((n - 1 - k.1 : ℕ) : ℤ) := by
      omega
    rw [harg] at htel
    linarith

/-- Key linear-bound lemma (covers all of Quadrant 1 and the low-difference halves of
Quadrants 2 and 3): for every integer `d ≤ n - 2s - 1`, `-φ(s) + (d + s) * c ≥ φ(d)`. -/
lemma linear_bound_le {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n s : ℕ}
    (hs1 : 1 ≤ s) (h3s : 3 * s ≤ n)
    (hopt : ∀ s' ≤ n / 2, shiftRevVal φ n s' ≤ shiftRevVal φ n s)
    {d : ℤ} (hd : d ≤ (n - 2 * s - 1 : ℕ)) :
    φ d ≤ -φ (s : ℤ) + ((d + (s : ℤ) : ℤ) : ℚ) * dualC φ n s := by
  have hspec := dual_params_spec hφ hs1 h3s hopt
  set c := dualC φ n s
  have hc_lo : delta φ s ≤ c := hspec.2.1
  have hc_hi : c ≤ delta φ (s + 1) := hspec.2.2.1
  have hA_hi : dualA φ n s ≤ delta φ (n - 2 * s + 1) := hspec.2.2.2.2.1
  have hB_hi : dualB φ n s ≤ delta φ (n - 2 * s) := hspec.2.2.2.2.2.2
  have hABc : dualA φ n s + dualB φ n s + ((n - s - 1 : ℕ) : ℚ) * c =
      φ ((n - 2 * s + 1 : ℕ) : ℤ) + φ (s : ℤ) := hspec.1
  by_cases hd_neg : d ≤ -(s : ℤ)
  · -- Subcase 1a: d ≤ -s
    set m : ℕ := (-d - s).toNat
    have hm_eq : (m : ℤ) = -d - s := Int.toNat_of_nonneg (by omega)
    have hd_eq : d = -((s + m : ℕ) : ℤ) := by push_cast; linarith
    have hds_eq : ((d + (s : ℤ) : ℤ) : ℚ) = -(m : ℚ) := by
      have : d + (s : ℤ) = -(m : ℤ) := by linarith
      rw [this]; push_cast; ring
    rw [hds_eq, hd_eq, hφ.odd]
    have hdiff : φ ((s + m : ℕ) : ℤ) - φ (s : ℤ) = ∑ t ∈ Finset.Ico s (s + m), delta φ (t + 1) :=
      (sum_delta_Ico_eq φ (by omega)).symm
    have hge : (m : ℚ) * c ≤ ∑ t ∈ Finset.Ico s (s + m), delta φ (t + 1) := by
      calc (m : ℚ) * c = ∑ _t ∈ Finset.Ico s (s + m), c := by simp
        _ ≤ ∑ t ∈ Finset.Ico s (s + m), delta φ (t + 1) := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            rw [Finset.mem_Ico] at ht
            exact le_trans hc_hi (hφ.delta_le_of_le (by omega) (by omega))
    linarith
  · by_cases hd_nonpos : d ≤ 0
    · -- Subcase 1b: -s < d ≤ 0
      set a : ℕ := (-d).toNat
      have ha_eq : (a : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      have ha_le : a ≤ s := by omega
      have hd_eq : d = -(a : ℤ) := by linarith
      have hds_eq : ((d + (s : ℤ) : ℤ) : ℚ) = ((s - a : ℕ) : ℚ) := by
        have : d + (s : ℤ) = ((s - a : ℕ) : ℤ) := by omega
        exact_mod_cast this
      rw [hds_eq, hd_eq, hφ.odd]
      have hdiff : φ (s : ℤ) - φ (a : ℤ) = ∑ t ∈ Finset.Ico a s, delta φ (t + 1) :=
        (sum_delta_Ico_eq φ ha_le).symm
      have hle : ∑ t ∈ Finset.Ico a s, delta φ (t + 1) ≤ ((s - a : ℕ) : ℚ) * c := by
        calc ∑ t ∈ Finset.Ico a s, delta φ (t + 1)
            ≤ ∑ _t ∈ Finset.Ico a s, c := by
              refine Finset.sum_le_sum (fun t ht => ?_)
              rw [Finset.mem_Ico] at ht
              exact le_trans (hφ.delta_le_of_le (by omega) (by omega)) hc_lo
          _ = ((s - a : ℕ) : ℚ) * c := by simp
      linarith
    · -- Subcase 1c: 0 < d ≤ d0 := n - 2s - 1
      set a : ℕ := d.toNat
      set d0 : ℕ := n - 2 * s - 1
      have ha_eq : (a : ℤ) = d := Int.toNat_of_nonneg (by omega)
      have ha_pos : 1 ≤ a := by omega
      have ha_le : a ≤ d0 := by omega
      have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr (by omega)
      -- At 0: L(0) = -φ(s) + s * c ≥ 0
      have hL0 : (0 : ℚ) ≤ -φ (s : ℤ) + (s : ℚ) * c := by
        rw [← sum_delta_eq hφ s]
        have : ∑ t ∈ Finset.range s, delta φ (t + 1) ≤ (s : ℚ) * c := by
          calc ∑ t ∈ Finset.range s, delta φ (t + 1)
              ≤ ∑ _t ∈ Finset.range s, c := by
                refine Finset.sum_le_sum (fun t ht => ?_)
                rw [Finset.mem_range] at ht
                exact le_trans (hφ.delta_le_of_le (by omega) (by omega)) hc_lo
            _ = (s : ℚ) * c := by simp
        linarith
      -- At d0: L(d0) = -φ(s) + (d0 + s) * c ≥ φ(d0)
      have hLd0 : φ (d0 : ℤ) ≤ -φ (s : ℤ) + ((d0 : ℚ) + (s : ℚ)) * c := by
        have hsum_d0 : ((d0 : ℚ) + (s : ℚ)) = ((n - s - 1 : ℕ) : ℚ) := by
          have : d0 + s = n - s - 1 := by omega
          exact_mod_cast this
        have hD_eq : delta φ (n - 2 * s + 1) + delta φ (n - 2 * s) =
            φ ((n - 2 * s + 1 : ℕ) : ℤ) - φ (d0 : ℤ) := by
          unfold delta
          have h1 : ((n - 2 * s + 1 : ℕ) : ℤ) - 1 = ((n - 2 * s : ℕ) : ℤ) := by omega
          have h2 : ((n - 2 * s : ℕ) : ℤ) - 1 = (d0 : ℤ) := by omega
          rw [h1, h2]; ring
        rw [hsum_d0]
        linarith
      -- Combine L(0) ≥ 0, L(d0) ≥ φ(d0), and secant inequality d0 * φ(a) ≤ a * φ(d0)
      have hsec := hφ.secant_ineq ha_le
      have hcomb : (d0 : ℚ) * φ (a : ℤ) ≤ (d0 : ℚ) * (-φ (s : ℤ) + ((a : ℚ) + (s : ℚ)) * c) := by
        have h1 : ((d0 : ℚ) - (a : ℚ)) * (0 : ℚ) ≤ ((d0 : ℚ) - (a : ℚ)) * (-φ (s : ℤ) + (s : ℚ) * c) :=
          mul_le_mul_of_nonneg_left hL0 (by linarith [show (a : ℚ) ≤ d0 from Nat.cast_le.mpr ha_le])
        have h2 : (a : ℚ) * φ (d0 : ℤ) ≤ (a : ℚ) * (-φ (s : ℤ) + ((d0 : ℚ) + (s : ℚ)) * c) :=
          mul_le_mul_of_nonneg_left hLd0 (Nat.cast_nonneg a)
        linarith
      have hres : φ (a : ℤ) ≤ -φ (s : ℤ) + ((a : ℚ) + (s : ℚ)) * c :=
        le_of_mul_le_mul_left hcomb hd0_pos
      rw [← ha_eq]
      have hcast : (((a : ℤ) + (s : ℤ) : ℤ) : ℚ) = (a : ℚ) + (s : ℚ) := by push_cast; ring
      rw [hcast]
      exact hres

/-- Quadrant 4 feasibility (`k ≥ n - s`, `j < s`). -/
lemma dual_quad4_feasible {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n s : ℕ}
    (hs1 : 1 ≤ s) (h3s : 3 * s ≤ n)
    {k j : Fin n} (hk : n - s ≤ k.1) (hj : j.1 < s) :
    φ ((k.1 : ℤ) - (j.1 : ℤ)) ≤ dualU φ n s k + dualV φ n s j := by
  unfold dualU dualV
  simp only [hk, hj, ↓reduceIte]
  set a : ℕ := n - 1 - k.1
  set b : ℕ := j.1
  have ha : a < s := by omega
  have hb : b < s := by omega
  have hkj : (k.1 : ℤ) - (j.1 : ℤ) = ((n - 1 - a - b : ℕ) : ℤ) := by omega
  rw [hkj]
  rcases le_total a b with hab | hba
  · -- a ≤ b: expand from diagonal (a, a)
    have htel := sum_two_deltas_eq φ (n := n) (r := a) (by omega)
    have hsplit_v : ∑ i ∈ Finset.range b, delta φ (n - 2 - 2 * i) =
        (∑ i ∈ Finset.range a, delta φ (n - 2 - 2 * i)) +
        ∑ i ∈ Finset.Ico a b, delta φ (n - 2 - 2 * i) :=
      (Finset.sum_range_add_sum_Ico _ hab).symm
    rw [hsplit_v]
    have hphi_diff : φ ((n - 1 - 2 * a : ℕ) : ℤ) - φ ((n - 1 - a - b : ℕ) : ℤ) =
        ∑ t ∈ Finset.Ico (n - 1 - a - b) (n - 1 - 2 * a), delta φ (t + 1) :=
      (sum_delta_Ico_eq φ (by omega)).symm
    have hreidx : ∑ t ∈ Finset.Ico (n - 1 - a - b) (n - 1 - 2 * a), delta φ (t + 1) =
        ∑ i ∈ Finset.Ico a b, delta φ (n - 1 - a - i) := by
      refine Finset.sum_nbij (fun t => n - 2 - a - t)
        (fun t ht => ?_)
        (fun t1 ht1 t2 ht2 h => ?_)
        (fun i hi => ?_)
        (fun t ht => ?_)
      · simp only [Finset.mem_Ico] at ht ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Ico] at ht1 ht2; dsimp only at h; omega
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hi
        refine ⟨n - 2 - a - i, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · dsimp only; omega
      · simp only [Finset.mem_Ico] at ht
        congr 1; omega
    have hterm_le : ∑ i ∈ Finset.Ico a b, delta φ (n - 2 - 2 * i) ≤
        ∑ i ∈ Finset.Ico a b, delta φ (n - 1 - a - i) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [Finset.mem_Ico] at hi
      exact hφ.delta_le_of_le (by omega) (by omega)
    linarith
  · -- b ≤ a: expand from diagonal (b, b)
    have htel := sum_two_deltas_eq φ (n := n) (r := b) (by omega)
    have hsplit_u : ∑ i ∈ Finset.range a, delta φ (n - 1 - 2 * i) =
        (∑ i ∈ Finset.range b, delta φ (n - 1 - 2 * i)) +
        ∑ i ∈ Finset.Ico b a, delta φ (n - 1 - 2 * i) :=
      (Finset.sum_range_add_sum_Ico _ hba).symm
    rw [hsplit_u]
    have hphi_diff : φ ((n - 1 - 2 * b : ℕ) : ℤ) - φ ((n - 1 - a - b : ℕ) : ℤ) =
        ∑ t ∈ Finset.Ico (n - 1 - a - b) (n - 1 - 2 * b), delta φ (t + 1) :=
      (sum_delta_Ico_eq φ (by omega)).symm
    have hreidx : ∑ t ∈ Finset.Ico (n - 1 - a - b) (n - 1 - 2 * b), delta φ (t + 1) =
        ∑ i ∈ Finset.Ico b a, delta φ (n - 1 - b - i) := by
      refine Finset.sum_nbij (fun t => n - 2 - b - t)
        (fun t ht => ?_)
        (fun t1 ht1 t2 ht2 h => ?_)
        (fun i hi => ?_)
        (fun t ht => ?_)
      · simp only [Finset.mem_Ico] at ht ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Ico] at ht1 ht2; dsimp only at h; omega
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hi
        refine ⟨n - 2 - b - i, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · dsimp only; omega
      · simp only [Finset.mem_Ico] at ht
        congr 1; omega
    have hterm_le : ∑ i ∈ Finset.Ico b a, delta φ (n - 1 - 2 * i) ≤
        ∑ i ∈ Finset.Ico b a, delta φ (n - 1 - b - i) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [Finset.mem_Ico] at hi
      exact hφ.delta_le_of_le (by omega) (by omega)
    linarith

/-- Full dual feasibility: `φ(k - j) ≤ u_k + v_j` for ALL `k, j : Fin n` (all four quadrants). -/
lemma dual_feasible {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n s : ℕ}
    (hs1 : 1 ≤ s) (h3s : 3 * s ≤ n)
    (hopt : ∀ s' ≤ n / 2, shiftRevVal φ n s' ≤ shiftRevVal φ n s)
    (k j : Fin n) :
    φ ((k.1 : ℤ) - (j.1 : ℤ)) ≤ dualU φ n s k + dualV φ n s j := by
  have hspec := dual_params_spec hφ hs1 h3s hopt
  set c := dualC φ n s
  set A := dualA φ n s
  set B := dualB φ n s
  have hc_hi : c ≤ delta φ (s + 1) := hspec.2.2.1
  have hA_lo : c ≤ A := hspec.2.2.2.1
  have hA_hi : A ≤ delta φ (n - 2 * s + 1) := hspec.2.2.2.2.1
  have hB_lo : c ≤ B := hspec.2.2.2.2.2.1
  have hB_hi : B ≤ delta φ (n - 2 * s) := hspec.2.2.2.2.2.2
  by_cases hk : k.1 < n - s
  · by_cases hj : j.1 < s
    · -- Quadrant 2: k < n - s, j < s
      by_cases hd : (k.1 : ℤ) - (j.1 : ℤ) ≤ (n - 2 * s - 1 : ℕ)
      · -- Low difference: compare v_j with v_s
        have hlin := linear_bound_le hφ hs1 h3s hopt hd
        let js : Fin n := ⟨s, by omega⟩
        have hq1 := dual_quad1_eq hφ hs1 h3s hopt hk (j := js) (le_refl s)
        have hv_ge : dualV φ n s js + ((s - j.1 : ℕ) : ℚ) * c ≤ dualV φ n s j := by
          unfold dualV
          simp only [js, lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, hj]
          have hsplit : ∑ i ∈ Finset.range (s - 1), delta φ (n - 2 - 2 * i) =
              (∑ i ∈ Finset.range j.1, delta φ (n - 2 - 2 * i)) +
              ∑ i ∈ Finset.Ico j.1 (s - 1), delta φ (n - 2 - 2 * i) :=
            (Finset.sum_range_add_sum_Ico _ (by omega)).symm
          have hsum_ge : ((s - 1 - j.1 : ℕ) : ℚ) * c ≤
              ∑ i ∈ Finset.Ico j.1 (s - 1), delta φ (n - 2 - 2 * i) := by
            calc ((s - 1 - j.1 : ℕ) : ℚ) * c = ∑ _i ∈ Finset.Ico j.1 (s - 1), c := by simp
              _ ≤ ∑ i ∈ Finset.Ico j.1 (s - 1), delta φ (n - 2 - 2 * i) := by
                  refine Finset.sum_le_sum (fun i hi => ?_)
                  rw [Finset.mem_Ico] at hi
                  exact le_trans hc_hi (hφ.delta_le_of_le (by omega) (by omega))
          have hcast : ((s - j.1 : ℕ) : ℚ) = ((s - 1 - j.1 : ℕ) : ℚ) + 1 := by
            have : s - j.1 = (s - 1 - j.1) + 1 := by omega
            exact_mod_cast this
          have hcmul : ((s - j.1 : ℕ) : ℚ) * c = ((s - 1 - j.1 : ℕ) : ℚ) * c + c := by
            rw [hcast]; ring
          change -∑ i ∈ Finset.range (s - 1), delta φ (n - 2 - 2 * i) - B +
              ((s - j.1 : ℕ) : ℚ) * c ≤
            -∑ i ∈ Finset.range j.1, delta φ (n - 2 - 2 * i)
          rw [hsplit, hcmul]
          linarith
        have hcoeff : (((k.1 : ℤ) - (js.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) + ((s - j.1 : ℕ) : ℚ) =
            (((k.1 : ℤ) - (j.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) := by
          simp only [js]
          have : ((s - j.1 : ℕ) : ℚ) = (s : ℚ) - (j.1 : ℚ) := Nat.cast_sub (by omega)
          rw [this]; push_cast; ring
        have hcmul2 : (((k.1 : ℤ) - (js.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) * c +
            ((s - j.1 : ℕ) : ℚ) * c =
            (((k.1 : ℤ) - (j.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) * c := by
          rw [← add_mul, hcoeff]
        linarith
      · -- High difference: k - j ≥ n - 2s, step down from Quadrant 4 at (n - s, j)
        let k0 : Fin n := ⟨n - s, by omega⟩
        have hq4 := dual_quad4_feasible hφ hs1 h3s (k := k0) (j := j) (le_refl (n - s)) hj
        have hu_rel : dualU φ n s k = dualU φ n s k0 - A - ((n - s - 1 - k.1 : ℕ) : ℚ) * c := by
          unfold dualU
          have hnot : ¬ (n - s ≤ k.1) := by omega
          simp only [k0, hnot, le_refl, ↓reduceIte]
          have h1 : n - 1 - (n - s) = s - 1 := by omega
          rw [h1]
        have hkj_nat : (k.1 : ℤ) - (j.1 : ℤ) = ((k.1 - j.1 : ℕ) : ℤ) := by omega
        have hk0j_nat : (k0.1 : ℤ) - (j.1 : ℤ) = ((n - s - j.1 : ℕ) : ℤ) := by
          simp only [k0]; omega
        rw [hkj_nat]
        rw [hk0j_nat] at hq4
        have hdiff : φ ((n - s - j.1 : ℕ) : ℤ) - φ ((k.1 - j.1 : ℕ) : ℤ) =
            ∑ t ∈ Finset.Ico (k.1 - j.1) (n - s - j.1), delta φ (t + 1) :=
          (sum_delta_Ico_eq φ (by omega)).symm
        have hsplit : ∑ t ∈ Finset.Ico (k.1 - j.1) (n - s - j.1), delta φ (t + 1) =
            (∑ t ∈ Finset.Ico (k.1 - j.1) (n - s - 1 - j.1), delta φ (t + 1)) +
            delta φ (n - s - j.1) := by
          have htop := Finset.sum_Ico_succ_top (f := fun t => delta φ (t + 1))
            (a := k.1 - j.1) (b := n - s - 1 - j.1) (by omega)
          have h1 : n - s - 1 - j.1 + 1 = n - s - j.1 := by omega
          rw [h1] at htop
          exact htop
        have htop_ge : A ≤ delta φ (n - s - j.1) :=
          le_trans hA_hi (hφ.delta_le_of_le (by omega) (by omega))
        have hsum_ge : ((n - s - 1 - k.1 : ℕ) : ℚ) * c ≤
            ∑ t ∈ Finset.Ico (k.1 - j.1) (n - s - 1 - j.1), delta φ (t + 1) := by
          have hcard : (n - s - 1 - j.1) - (k.1 - j.1) = n - s - 1 - k.1 := by omega
          calc ((n - s - 1 - k.1 : ℕ) : ℚ) * c
              = ∑ _t ∈ Finset.Ico (k.1 - j.1) (n - s - 1 - j.1), c := by
                simp [hcard]
            _ ≤ ∑ t ∈ Finset.Ico (k.1 - j.1) (n - s - 1 - j.1), delta φ (t + 1) := by
                refine Finset.sum_le_sum (fun t ht => ?_)
                rw [Finset.mem_Ico] at ht
                exact le_trans hc_hi (hφ.delta_le_of_le (by omega) (by omega))
        linarith
    · -- Quadrant 1: k < n - s, j ≥ s
      have hj' : s ≤ j.1 := by omega
      rw [dual_quad1_eq hφ hs1 h3s hopt hk hj']
      exact linear_bound_le hφ hs1 h3s hopt (by omega)
  · have hk' : n - s ≤ k.1 := by omega
    by_cases hj : j.1 < s
    · -- Quadrant 4: k ≥ n - s, j < s
      exact dual_quad4_feasible hφ hs1 h3s hk' hj
    · -- Quadrant 3: k ≥ n - s, j ≥ s
      have hj' : s ≤ j.1 := by omega
      by_cases hd : (k.1 : ℤ) - (j.1 : ℤ) ≤ (n - 2 * s - 1 : ℕ)
      · -- Low difference: compare u_k with u_{n - s - 1}
        have hlin := linear_bound_le hφ hs1 h3s hopt hd
        let k1 : Fin n := ⟨n - s - 1, by omega⟩
        have hq1 := dual_quad1_eq hφ hs1 h3s hopt (k := k1) (j := j) (by simp [k1]; omega) hj'
        have hu_ge : dualU φ n s k1 + ((k.1 - (n - s - 1) : ℕ) : ℚ) * c ≤ dualU φ n s k := by
          unfold dualU
          have hnot : ¬ (n - s ≤ k1.1) := by simp [k1]; omega
          simp only [k1, hnot, hk', ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
          have hsplit : ∑ i ∈ Finset.range (s - 1), delta φ (n - 1 - 2 * i) =
              (∑ i ∈ Finset.range (n - 1 - k.1), delta φ (n - 1 - 2 * i)) +
              ∑ i ∈ Finset.Ico (n - 1 - k.1) (s - 1), delta φ (n - 1 - 2 * i) :=
            (Finset.sum_range_add_sum_Ico _ (by omega)).symm
          have hsum_ge : ((s - 1 - (n - 1 - k.1) : ℕ) : ℚ) * c ≤
              ∑ i ∈ Finset.Ico (n - 1 - k.1) (s - 1), delta φ (n - 1 - 2 * i) := by
            calc ((s - 1 - (n - 1 - k.1) : ℕ) : ℚ) * c
                = ∑ _i ∈ Finset.Ico (n - 1 - k.1) (s - 1), c := by simp
              _ ≤ ∑ i ∈ Finset.Ico (n - 1 - k.1) (s - 1), delta φ (n - 1 - 2 * i) := by
                  refine Finset.sum_le_sum (fun i hi => ?_)
                  rw [Finset.mem_Ico] at hi
                  exact le_trans hc_hi (hφ.delta_le_of_le (by omega) (by omega))
          have hcast : ((k.1 - (n - s - 1) : ℕ) : ℚ) =
              ((s - 1 - (n - 1 - k.1) : ℕ) : ℚ) + 1 := by
            have : k.1 - (n - s - 1) = (s - 1 - (n - 1 - k.1)) + 1 := by omega
            exact_mod_cast this
          have hcmul : ((k.1 - (n - s - 1) : ℕ) : ℚ) * c =
              ((s - 1 - (n - 1 - k.1) : ℕ) : ℚ) * c + c := by
            rw [hcast]; ring
          change (φ ((n - 1 : ℕ) : ℤ) - ∑ i ∈ Finset.range (s - 1), delta φ (n - 1 - 2 * i)) -
              A + ((k.1 - (n - s - 1) : ℕ) : ℚ) * c ≤
            φ ((n - 1 : ℕ) : ℤ) - ∑ i ∈ Finset.range (n - 1 - k.1), delta φ (n - 1 - 2 * i)
          rw [hsplit, hcmul]
          linarith
        have hcoeff : (((k1.1 : ℤ) - (j.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) +
            ((k.1 - (n - s - 1) : ℕ) : ℚ) =
            (((k.1 : ℤ) - (j.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) := by
          simp only [k1]
          have : ((k.1 - (n - s - 1) : ℕ) : ℚ) = (k.1 : ℚ) - ((n - s - 1 : ℕ) : ℚ) :=
            Nat.cast_sub (by omega)
          rw [this]; push_cast; ring
        have hcmul2 : (((k1.1 : ℤ) - (j.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) * c +
            ((k.1 - (n - s - 1) : ℕ) : ℚ) * c =
            (((k.1 : ℤ) - (j.1 : ℤ) + (s : ℤ) : ℤ) : ℚ) * c := by
          rw [← add_mul, hcoeff]
        linarith
      · -- High difference: k - j ≥ n - 2s, step down from Quadrant 4 at (k, s - 1)
        let j0 : Fin n := ⟨s - 1, by omega⟩
        have hq4 := dual_quad4_feasible hφ hs1 h3s (k := k) (j := j0) hk' (by simp [j0]; omega)
        have hv_rel : dualV φ n s j = dualV φ n s j0 - B - ((j.1 - s : ℕ) : ℚ) * c := by
          unfold dualV
          have hnot : ¬ (j.1 < s) := by omega
          have hj0 : j0.1 < s := by simp [j0]; omega
          simp only [j0, hnot, hj0, ↓reduceIte]; rfl
        have hkj_nat : (k.1 : ℤ) - (j.1 : ℤ) = ((k.1 - j.1 : ℕ) : ℤ) := by omega
        have hkj0_nat : (k.1 : ℤ) - (j0.1 : ℤ) = ((k.1 - (s - 1) : ℕ) : ℤ) := by
          simp only [j0]; omega
        rw [hkj_nat]
        rw [hkj0_nat] at hq4
        have hdiff : φ ((k.1 - (s - 1) : ℕ) : ℤ) - φ ((k.1 - j.1 : ℕ) : ℤ) =
            ∑ t ∈ Finset.Ico (k.1 - j.1) (k.1 - (s - 1)), delta φ (t + 1) :=
          (sum_delta_Ico_eq φ (by omega)).symm
        have hsplit : ∑ t ∈ Finset.Ico (k.1 - j.1) (k.1 - (s - 1)), delta φ (t + 1) =
            (∑ t ∈ Finset.Ico (k.1 - j.1) (k.1 - s), delta φ (t + 1)) +
            delta φ (k.1 - (s - 1)) := by
          have htop := Finset.sum_Ico_succ_top (f := fun t => delta φ (t + 1))
            (a := k.1 - j.1) (b := k.1 - s) (by omega)
          have h1 : k.1 - s + 1 = k.1 - (s - 1) := by omega
          rw [h1] at htop
          exact htop
        have htop_ge : B ≤ delta φ (k.1 - (s - 1)) :=
          le_trans hB_hi (hφ.delta_le_of_le (by omega) (by omega))
        have hsum_ge : ((j.1 - s : ℕ) : ℚ) * c ≤
            ∑ t ∈ Finset.Ico (k.1 - j.1) (k.1 - s), delta φ (t + 1) := by
          have hcard : (k.1 - s) - (k.1 - j.1) = j.1 - s := by omega
          calc ((j.1 - s : ℕ) : ℚ) * c
              = ∑ _t ∈ Finset.Ico (k.1 - j.1) (k.1 - s), c := by simp [hcard]
            _ ≤ ∑ t ∈ Finset.Ico (k.1 - j.1) (k.1 - s), delta φ (t + 1) := by
                refine Finset.sum_le_sum (fun t ht => ?_)
                rw [Finset.mem_Ico] at ht
                exact le_trans hc_hi (hφ.delta_le_of_le (by omega) (by omega))
        linarith

/-! ## Section 5: Main Theorems -/

/-- **Theorem 1 (General Odd-Convex Permutation Maximum Theorem):**
For every `n ≥ 1` and every odd function `φ : ℤ → ℚ` with non-decreasing forward differences
on `ℤ≥1`, there exists `s ≤ n / 3` such that the shift-and-reverse permutation `σ_{n, s}`
maximizes `∑ k : Fin n, φ (k - σ k)` over the entire symmetric group `S_n`. -/
theorem max_permSum_oddConvex {φ : ℤ → ℚ} (hφ : IsOddConvex φ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (s : ℕ) (hs : s ≤ n), s ≤ n / 3 ∧
      ∀ σ : Equiv.Perm (Fin n), permSum φ n σ ≤ permSum φ n (shiftRevPerm n s hs) := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨s, hs1, h3s, hopt⟩ := exists_opt_s hφ hn3
    refine ⟨s, by omega, by omega, ?_⟩
    intro σ
    rw [permSum_shiftRevPerm hφ (by omega)]
    rw [← dual_sum_eq hφ hs1 h3s hopt]
    unfold permSum
    have hperm := Equiv.sum_comp σ (dualV φ n s)
    rw [← hperm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => dual_feasible hφ hs1 h3s hopt k (σ k))
  · -- Small cases n = 1 and n = 2: every permutation has permSum = 0
    refine ⟨0, Nat.zero_le n, Nat.zero_le _, ?_⟩
    intro σ
    have h0 : permSum φ n (shiftRevPerm n 0 (Nat.zero_le n)) = 0 := by
      rw [permSum_shiftRevPerm hφ (Nat.zero_le n)]
      unfold shiftRevVal
      simp [hφ.map_zero]
    rw [h0]
    unfold permSum
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · simp only [Fin.sum_univ_one]
      simp [hφ.map_zero]
    · rw [Fin.sum_univ_two]
      have h0_lt := (σ 0).2
      have h1_lt := (σ 1).2
      have hne : (σ 0).1 ≠ (σ 1).1 := fun h => by
        have := σ.injective (Fin.ext h); simp at this
      have hcases : ((σ 0).1 = 0 ∧ (σ 1).1 = 1) ∨ ((σ 0).1 = 1 ∧ (σ 1).1 = 0) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp [h0, h1, hφ.map_zero]
      · simp only [Fin.val_zero, Fin.val_one, h0, h1, Nat.cast_zero, Nat.cast_one,
          zero_sub, sub_zero, hφ.odd]
        ring_nf; exact le_refl 0

/-- Symmetry of odd-power sums under permutation inversion: `F_pow q n σ⁻¹ = - F_pow q n σ`. -/
lemma F_pow_inv_eq_neg {q n : ℕ} (hq : Odd q) (σ : Equiv.Perm (Fin n)) :
    F_pow q n σ⁻¹ = -F_pow q n σ := by
  unfold F_pow
  have hcomp := Equiv.sum_comp σ (fun j : Fin n => ((j.1 : ℤ) - ((σ⁻¹ j).1 : ℤ)) ^ q)
  rw [← hcomp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hinv : σ⁻¹ (σ k) = k := by
    rw [Equiv.Perm.inv_def]
    exact σ.symm_apply_apply k
  rw [hinv]
  have hneg : ((σ k).1 : ℤ) - (k.1 : ℤ) = -((k.1 : ℤ) - ((σ k).1 : ℤ)) := by ring
  rw [hneg, hq.neg_pow]

/-- **Theorem 2 (Complete Resolution of Pain's Conjecture, INTEGERS 26, 2026, #A125):**
For every odd integer `q ≥ 1` and every `n ≥ 1`, there exists `s ≤ n / 3` such that the
shift-and-reverse permutation `σ_{n, s}` achieves the global maximum of both `F_{q, n}(σ)`
and `|F_{q, n}(σ)|` over all `σ ∈ S_n`. -/
theorem pain_conjecture_all_odd_powers {q n : ℕ} (hq : Odd q) (hn : 1 ≤ n) :
    ∃ (s : ℕ) (hs : s ≤ n), s ≤ n / 3 ∧
      ∀ σ : Equiv.Perm (Fin n),
        |F_pow q n σ| ≤ F_pow q n (shiftRevPerm n s hs) := by
  obtain ⟨s, hs, hs3, hmax⟩ := max_permSum_oddConvex (isOddConvex_pow hq) hn
  refine ⟨s, hs, hs3, ?_⟩
  have hcast_eq : ∀ τ : Equiv.Perm (Fin n),
      (F_pow q n τ : ℚ) = permSum (fun t : ℤ => (t : ℚ) ^ q) n τ := by
    intro τ
    unfold F_pow permSum
    push_cast
    rfl
  have hle : ∀ τ : Equiv.Perm (Fin n), F_pow q n τ ≤ F_pow q n (shiftRevPerm n s hs) := by
    intro τ
    have hq_le := hmax τ
    rw [← hcast_eq τ, ← hcast_eq (shiftRevPerm n s hs)] at hq_le
    exact_mod_cast hq_le
  intro σ
  rw [abs_le]
  refine ⟨?_, hle σ⟩
  have hinv := hle σ⁻¹
  rw [F_pow_inv_eq_neg hq σ] at hinv
  linarith

/-! ## Section 6: Exact Closed-Form Formulas for `q = 3` and `q = 5` -/

/-- Exact factored identity for `q = 3`:
`F_{3, n}(σ_{n, s}) = s * (n - s - 1) * (n - s) * (n - s + 1)`. -/
lemma F_pow_three_shiftRevPerm {n s : ℕ} (hs : s ≤ n) :
    F_pow 3 n (shiftRevPerm n s hs) =
      (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) := by
  have hq : Odd 3 := ⟨1, rfl⟩
  have hcast : (F_pow 3 n (shiftRevPerm n s hs) : ℚ) =
      shiftRevVal (fun t : ℤ => (t : ℚ) ^ 3) n s := by
    rw [← permSum_shiftRevPerm (isOddConvex_pow hq) hs]
    unfold F_pow permSum; push_cast; rfl
  suffices h : (shiftRevVal (fun t : ℤ => (t : ℚ) ^ 3) n s) =
      (s : ℚ) * ((n : ℚ) - s - 1) * ((n : ℚ) - s) * ((n : ℚ) - s + 1) by
    rw [h] at hcast
    exact_mod_cast hcast
  unfold shiftRevVal
  have hns : ((n - s : ℕ) : ℚ) = (n : ℚ) - (s : ℚ) := Nat.cast_sub hs
  rw [hns]
  have hsum : ∀ k : ℕ, ∑ r ∈ Finset.range k, ((n : ℚ) - 1 - 2 * (r : ℚ)) ^ 3 =
      (k : ℚ) * ((n : ℚ) - k) * (((n : ℚ) - k) ^ 2 + (k : ℚ) ^ 2 - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsum_cast : ∑ r ∈ Finset.range s, (((n : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : ℚ) ^ 3 =
      (s : ℚ) * ((n : ℚ) - s) * (((n : ℚ) - s) ^ 2 + (s : ℚ) ^ 2 - 1) := by
    convert hsum s using 2 with r
    push_cast; ring
  rw [hsum_cast]
  push_cast
  ring

/-- **Theorem 3 (Exact Closed Form for `q = 3` and All `n ≥ 1`):**
For every `n ≥ 1`, setting `s = (n + 1) / 4`, the shift-and-reverse permutation `σ_{n, s}`
attains the exact global maximum
`max_{σ ∈ S_n} ∑_{k=1}^n (k - σ(k))^3 = s * (n - s - 1) * (n - s) * (n - s + 1)`. -/
theorem pain_exact_cube_formula {n : ℕ} (hn : 1 ≤ n) :
    let s := (n + 1) / 4
    ∃ hs : s ≤ n,
      F_pow 3 n (shiftRevPerm n s hs) =
        (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) ∧
      ∀ σ : Equiv.Perm (Fin n),
        |F_pow 3 n σ| ≤ (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) := by
  dsimp only
  set s0 : ℕ := (n + 1) / 4
  have hs0 : s0 ≤ n := by omega
  refine ⟨hs0, F_pow_three_shiftRevPerm hs0, ?_⟩
  obtain ⟨s, hs, hs3, hmax⟩ := pain_conjecture_all_odd_powers (q := 3) ⟨1, rfl⟩ hn
  -- Compare s*(n-s-1)*(n-s)*(n-s+1) at s vs s0 = (n+1)/4 using unimodality!
  have hval_le : ∀ a : ℕ, a ≤ n →
      (a : ℤ) * ((n : ℤ) - a - 1) * ((n : ℤ) - a) * ((n : ℤ) - a + 1) ≤
      (s0 : ℤ) * ((n : ℤ) - s0 - 1) * ((n : ℤ) - s0) * ((n : ℤ) - s0 + 1) := by
    let g : ℕ → ℤ := fun a => (a : ℤ) * ((n : ℤ) - a - 1) * ((n : ℤ) - a) * ((n : ℤ) - a + 1)
    have hstep : ∀ a : ℕ, g (a + 1) - g a =
        ((n : ℤ) - a - 1) * ((n : ℤ) - a) * ((n : ℤ) - 4 * a - 2) := by
      intro a; simp only [g]; push_cast; ring
    have hinc : ∀ a : ℕ, a < s0 → g a ≤ g (a + 1) := by
      intro a ha
      have h1 : (0 : ℤ) ≤ (n : ℤ) - a - 1 := by omega
      have h2 : (0 : ℤ) ≤ (n : ℤ) - a := by omega
      have h3 : (0 : ℤ) ≤ (n : ℤ) - 4 * a - 2 := by omega
      have hprod : (0 : ℤ) ≤ ((n : ℤ) - a - 1) * ((n : ℤ) - a) * ((n : ℤ) - 4 * a - 2) := by
        positivity
      linarith [hstep a]
    have hdec : ∀ a : ℕ, s0 ≤ a → a + 1 ≤ n → g (a + 1) ≤ g a := by
      intro a ha han
      have h1 : (0 : ℤ) ≤ (n : ℤ) - a - 1 := by omega
      have h2 : (0 : ℤ) ≤ (n : ℤ) - a := by omega
      have h3 : (n : ℤ) - 4 * a - 2 ≤ 0 := by omega
      have hprod : ((n : ℤ) - a - 1) * ((n : ℤ) - a) * ((n : ℤ) - 4 * a - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) h3
      linarith [hstep a]
    intro a han
    rcases le_total a s0 with hle | hge
    · have hup : ∀ d : ℕ, a + d ≤ s0 → g a ≤ g (a + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (hinc (a + d) (by omega))
      have := hup (s0 - a) (by omega)
      rwa [Nat.add_sub_of_le hle] at this
    · have hdn : ∀ d : ℕ, s0 + d ≤ n → g (s0 + d) ≤ g s0 := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (hdec (s0 + d) (by omega) (by omega)) (ih (by omega))
      have := hdn (a - s0) (by omega)
      rwa [Nat.add_sub_of_le hge] at this
  intro σ
  have h1 := hmax σ
  rw [F_pow_three_shiftRevPerm hs] at h1
  exact le_trans h1 (hval_le s hs)

/-- **Theorem 4 (Exact Factored Formula for `q = 5` and All `n ≥ 1`, `s ≤ n`):**
`3 * F_{5, n}(σ_{n, s}) = s * (n - s) * ((n - s)^2 - 1) * (3 * (n - s)^2 + 10 * s^2 - 7)`. -/
theorem pain_exact_fifth_formula {n s : ℕ} (hs : s ≤ n) :
    3 * F_pow 5 n (shiftRevPerm n s hs) =
      (s : ℤ) * ((n : ℤ) - s) * (((n : ℤ) - s) ^ 2 - 1) *
        (3 * ((n : ℤ) - s) ^ 2 + 10 * (s : ℤ) ^ 2 - 7) := by
  have hq : Odd 5 := ⟨2, rfl⟩
  have hcast : (F_pow 5 n (shiftRevPerm n s hs) : ℚ) =
      shiftRevVal (fun t : ℤ => (t : ℚ) ^ 5) n s := by
    rw [← permSum_shiftRevPerm (isOddConvex_pow hq) hs]
    unfold F_pow permSum; push_cast; rfl
  suffices h : 3 * shiftRevVal (fun t : ℤ => (t : ℚ) ^ 5) n s =
      (s : ℚ) * ((n : ℚ) - s) * (((n : ℚ) - s) ^ 2 - 1) *
        (3 * ((n : ℚ) - s) ^ 2 + 10 * (s : ℚ) ^ 2 - 7) by
    have h' : (3 * F_pow 5 n (shiftRevPerm n s hs) : ℚ) =
        (s : ℚ) * ((n : ℚ) - s) * (((n : ℚ) - s) ^ 2 - 1) *
          (3 * ((n : ℚ) - s) ^ 2 + 10 * (s : ℚ) ^ 2 - 7) := by
      rw [hcast]; exact h
    exact_mod_cast h'
  unfold shiftRevVal
  have hns : ((n - s : ℕ) : ℚ) = (n : ℚ) - (s : ℚ) := Nat.cast_sub hs
  rw [hns]
  have hsum : ∀ k : ℕ, 3 * (∑ r ∈ Finset.range k, ((n : ℚ) - 1 - 2 * (r : ℚ)) ^ 5) =
      (k : ℚ) * ((n : ℚ) - k) *
        (3 * ((n : ℚ) - k) ^ 4 + 10 * ((n : ℚ) - k) ^ 2 * ((k : ℚ) ^ 2 - 1) +
          ((k : ℚ) ^ 2 - 1) * (3 * (k : ℚ) ^ 2 - 7)) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hsum_cast : 3 * (∑ r ∈ Finset.range s, (((n : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : ℚ) ^ 5) =
      (s : ℚ) * ((n : ℚ) - s) *
        (3 * ((n : ℚ) - s) ^ 4 + 10 * ((n : ℚ) - s) ^ 2 * ((s : ℚ) ^ 2 - 1) +
          ((s : ℚ) ^ 2 - 1) * (3 * (s : ℚ) ^ 2 - 7)) := by
    convert hsum s using 3 with r
    push_cast; ring
  have hmul : 3 * ((∑ r ∈ Finset.range s, (((n : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : ℚ) ^ 5) -
      ((n : ℚ) - s) * ((s : ℤ) : ℚ) ^ 5) =
      3 * (∑ r ∈ Finset.range s, (((n : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : ℚ) ^ 5) -
      3 * (((n : ℚ) - s) * ((s : ℤ) : ℚ) ^ 5) := by ring
  rw [hmul, hsum_cast]
  push_cast
  ring

end PainOddPowers

#print axioms PainOddPowers.max_permSum_oddConvex
#print axioms PainOddPowers.pain_conjecture_all_odd_powers
#print axioms PainOddPowers.pain_exact_cube_formula
#print axioms PainOddPowers.pain_exact_fifth_formula
