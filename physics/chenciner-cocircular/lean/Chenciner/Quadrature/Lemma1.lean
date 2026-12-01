/-
The weighted quadrature inequality (Lemma 1, eq. (9), of the paper), in a measure-free form.

Restructuring with respect to the paper.  The paper represents a convex decreasing kernel as an
integral of triangle kernels against its second-derivative measure (eq. (10)).  Here:

* `tri_quadrature`     : (9) for a single triangle kernel `u ↦ (z - u)_+` (the paper's backward
                          induction, using `W_scale_mono`/`W_scale_anti` for `V`, `R`);
* `discrete_convex_nonneg` : a finite "second-order majorisation" principle, proved by induction
                          on the largest node, replacing the integral representation (10);
* `quadrature_finite`  : (9) for every kernel that is convex, antitone and nonnegative on
                          `[d, ∞)` — no tangent extension below `d` is needed;
* `quadrature_tsum`    : the countable-source version.
-/
import Chenciner.Quadrature.Triangle
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
open Finset

namespace Chenciner

/-- A *separated weighted source* at distance at least `d`: points `t i ≥ d` with positive weights
`q i ≤ t i` such that any two distinct points are at distance at least the larger of their
weights (paper, hypothesis of (9)). -/
structure SepSource {ι : Type*} (t q : ι → ℝ) (d : ℝ) : Prop where
  q_pos : ∀ i, 0 < q i
  q_le : ∀ i, q i ≤ t i
  d_le : ∀ i, d ≤ t i
  sep : ∀ i j, i ≠ j → max (q i) (q j) ≤ |t i - t j|

theorem sq_mul_max_div (a : ℝ) {s : ℝ} (hs : 0 < s) : s ^ 2 * max (a / s) 0 = s * max a 0 := by
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha, max_eq_right (div_nonpos_of_nonpos_of_nonneg ha hs.le)]; simp
  · rw [max_eq_left ha.le, max_eq_left (div_pos ha hs).le]; field_simp

/-- The one-step inequality (8) of the paper for a triangle kernel. -/
theorem tri_step (a : ℝ) {s h q : ℝ} (hs : 0 < s) (hh : 0 < h) (hqs : q ≤ s) (hqh : q ≤ h) :
    q * max a 0 + h ^ 2 * W (a / h - 1) ≤ s ^ 2 * W (a / s) := by
  have hm : 0 ≤ max a 0 := le_max_right _ _
  rcases le_total s h with hsh | hhs
  · have h1 := W_scale_anti a hs hsh
    have h2 : s ^ 2 * W (a / s) = s * max a 0 + s ^ 2 * W (a / s - 1) := by
      rw [W_step (a / s), mul_add, sq_mul_max_div a hs]
    have h3 := mul_le_mul_of_nonneg_right hqs hm
    linarith
  · have h1 := W_scale_mono a hh hhs
    have h2 : h ^ 2 * W (a / h) = h * max a 0 + h ^ 2 * W (a / h - 1) := by
      rw [W_step (a / h), mul_add, sq_mul_max_div a hh]
    have h3 := mul_le_mul_of_nonneg_right hqh hm
    linarith

theorem tri_aux {ι : Type*} [DecidableEq ι] {t q : ι → ℝ} {d : ℝ} (hsrc : SepSource t q d)
    (z : ℝ) (F : Finset ι) :
    ∀ s : ℝ, 0 < s → ∀ i0 ∈ F, (∀ i ∈ F, t i0 ≤ t i) → q i0 ≤ s →
      ∑ i ∈ F, q i * max (z - t i) 0 ≤ s ^ 2 * W ((z - t i0) / s) := by
  induction F using Finset.induction_on_min_value t with
  | empty => intro s _ i0 hi0; simp at hi0
  | insert a F' ha hmin ih =>
    intro s hs i0 hi0 hmin0 hqs
    have hia : i0 = a := by
      by_contra hne
      have hi0' : i0 ∈ F' := (Finset.mem_insert.mp hi0).resolve_left hne
      have e : t i0 = t a := le_antisymm (hmin0 a (Finset.mem_insert_self _ _)) (hmin i0 hi0')
      have := hsrc.sep i0 a hne
      rw [e, sub_self, abs_zero] at this
      exact absurd (lt_of_lt_of_le (hsrc.q_pos i0) ((le_max_left _ _).trans this)) (lt_irrefl _)
    subst hia
    rw [Finset.sum_insert ha]
    by_cases hF' : F'.Nonempty
    · obtain ⟨i1, hi1, hmin1⟩ := F'.exists_min_image t hF'
      have hne : i0 ≠ i1 := fun e => ha (e ▸ hi1)
      have hsep := hsrc.sep i0 i1 hne
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmin i1 hi1))] at hsep
      have hh : 0 < t i1 - t i0 := lt_of_lt_of_le (hsrc.q_pos i0) ((le_max_left _ _).trans hsep)
      have h1 := ih (t i1 - t i0) hh i1 hi1 hmin1 ((le_max_right _ _).trans hsep)
      have e : (z - t i1) / (t i1 - t i0) = (z - t i0) / (t i1 - t i0) - 1 := by
        field_simp; ring
      rw [e] at h1
      have h2 := tri_step (z - t i0) hs hh hqs ((le_max_left _ _).trans hsep)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF']
      simp only [Finset.sum_empty, add_zero]
      have hm : 0 ≤ max (z - t i0) 0 := le_max_right _ _
      calc q i0 * max (z - t i0) 0 ≤ s * max (z - t i0) 0 := mul_le_mul_of_nonneg_right hqs hm
        _ = s ^ 2 * max ((z - t i0) / s) 0 := (sq_mul_max_div _ hs).symm
        _ ≤ s ^ 2 * W ((z - t i0) / s) := mul_le_mul_of_nonneg_left (max_le_W _) (by positivity)

/-- **Lemma 1, eq. (9), for a triangle kernel** `u ↦ (z - u)_+`:
`∑ q_i (z - t_i)_+ ≤ d ∑_{j ≥ 1} (z - j d)_+ = d² W(z/d - 1)`. -/
theorem tri_quadrature {ι : Type*} [DecidableEq ι] {t q : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (hsrc : SepSource t q d) (F : Finset ι) (z : ℝ) :
    ∑ i ∈ F, q i * max (z - t i) 0 ≤ d ^ 2 * W (z / d - 1) := by
  by_cases hF : F.Nonempty
  · obtain ⟨i0, hi0, hmin⟩ := F.exists_min_image t hF
    have ht0 : 0 < t i0 := lt_of_lt_of_le hd (hsrc.d_le i0)
    have h1 := tri_aux hsrc z F (t i0) ht0 i0 hi0 hmin (hsrc.q_le i0)
    have e : (z - t i0) / t i0 = z / t i0 - 1 := by field_simp
    rw [e] at h1
    exact h1.trans (W_scale_anti z hd (hsrc.d_le i0))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simpa using mul_nonneg (sq_nonneg d) (W_nonneg _)

/-- **Discrete second-order majorisation.**  Let `u k` be finitely many nodes in `[lo, a]`, one of
them equal to `a`, with signed weights `c k` such that `∑ c_k (z - u_k)_+ ≥ 0` for all `z ≤ a`.
Then `∑ c_k φ(u_k) ≥ 0` for every `φ` convex on `[lo, a]`, vanishing at `a` and nonnegative at the
nodes.  This replaces the integral representation (10) of the paper. -/
theorem discrete_convex_nonneg {κ : Type*} [DecidableEq κ] (u c : κ → ℝ) (S : Finset κ) :
    ∀ (φ : ℝ → ℝ) (lo a : ℝ), (∃ k ∈ S, u k = a) → (∀ k ∈ S, lo ≤ u k) → (∀ k ∈ S, u k ≤ a) →
      ConvexOn ℝ (Set.Icc lo a) φ → φ a = 0 → (∀ k ∈ S, 0 ≤ φ (u k)) →
      (∀ z, z ≤ a → 0 ≤ ∑ k ∈ S, c k * max (z - u k) 0) → 0 ≤ ∑ k ∈ S, c k * φ (u k) := by
  induction S using Finset.induction_on_max_value u with
  | empty => intro φ lo a ⟨k, hk, _⟩; simp at hk
  | insert a0 s ha0 hmax ih =>
    intro φ lo a ⟨k, hk, hka⟩ hlo hle hconv hφa hpos hH
    have hua : u a0 = a := by
      refine le_antisymm (hle a0 (Finset.mem_insert_self _ _)) ?_
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hka.ge
      · exact hka ▸ hmax k hk'
    rw [Finset.sum_insert ha0, hua, hφa, mul_zero, zero_add]
    have hHs : ∀ z, z ≤ a → 0 ≤ ∑ k ∈ s, c k * max (z - u k) 0 := by
      intro z hz
      have := hH z hz
      rwa [Finset.sum_insert ha0, hua, max_eq_right (sub_nonpos.mpr hz), mul_zero, zero_add]
        at this
    have hlo' : ∀ k ∈ s, lo ≤ u k := fun k hk => hlo k (Finset.mem_insert_of_mem hk)
    have hle' : ∀ k ∈ s, u k ≤ a := fun k hk => hle k (Finset.mem_insert_of_mem hk)
    have hpos' : ∀ k ∈ s, 0 ≤ φ (u k) := fun k hk => hpos k (Finset.mem_insert_of_mem hk)
    by_cases hs : s.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
    obtain ⟨a1, ha1, hmax1⟩ := s.exists_max_image u hs
    rcases eq_or_lt_of_le (hle' a1 ha1) with h1 | h1
    · exact ih φ lo a ⟨a1, ha1, h1⟩ hlo' hle' hconv hφa hpos' hHs
    · -- subtract the chord through `(u a1, φ (u a1))` and `(a, 0)`
      have hD1 : 0 < a - u a1 := sub_pos.mpr h1
      set σ : ℝ := φ (u a1) / (a - u a1) with hσdef
      have hσ : 0 ≤ σ := div_nonneg (hpos' a1 ha1) hD1.le
      have hlo_a : lo ≤ a := (hlo' a1 ha1).trans h1.le
      have hconv' : ConvexOn ℝ (Set.Icc lo (u a1)) (fun x => φ x - σ * (a - x)) := by
        refine ⟨convex_Icc _ _, fun x hx y hy α β hα hβ hαβ => ?_⟩
        have hsub : Set.Icc lo (u a1) ⊆ Set.Icc lo a := Set.Icc_subset_Icc_right h1.le
        have := hconv.2 (hsub hx) (hsub hy) hα hβ hαβ
        simp only [smul_eq_mul] at this ⊢
        have e : α * (φ x - σ * (a - x)) + β * (φ y - σ * (a - y))
            = α * φ x + β * φ y - σ * (a - (α * x + β * y)) := by
          linear_combination (-σ * a) * hαβ
        rw [e]; linarith
      have hφ'a1 : (fun x => φ x - σ * (a - x)) (u a1) = 0 := by
        simp only [hσdef]; field_simp; ring
      have hpos'' : ∀ k ∈ s, 0 ≤ (fun x => φ x - σ * (a - x)) (u k) := by
        intro k hk
        have hk1 : u k ≤ u a1 := hmax1 k hk
        have hD2 : 0 < a - u k := by linarith
        have hmem1 : u k ∈ Set.Icc lo a := ⟨hlo' k hk, hle' k hk⟩
        have hmem2 : a ∈ Set.Icc lo a := ⟨hlo_a, le_rfl⟩
        have hα : 0 ≤ (a - u a1) / (a - u k) := div_nonneg hD1.le hD2.le
        have hβ : 0 ≤ (u a1 - u k) / (a - u k) := div_nonneg (by linarith) hD2.le
        have hαβ : (a - u a1) / (a - u k) + (u a1 - u k) / (a - u k) = 1 := by
          field_simp; ring
        have := hconv.2 hmem1 hmem2 hα hβ hαβ
        simp only [smul_eq_mul] at this
        have e : (a - u a1) / (a - u k) * u k + (u a1 - u k) / (a - u k) * a = u a1 := by
          field_simp; ring
        rw [e, hφa, mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ hD2] at this
        show 0 ≤ φ (u k) - σ * (a - u k)
        rw [sub_nonneg, hσdef, div_mul_eq_mul_div, div_le_iff₀ hD1]
        linarith
      have hIH := ih (fun x => φ x - σ * (a - x)) lo (u a1) ⟨a1, ha1, rfl⟩ hlo' hmax1 hconv'
        hφ'a1 hpos'' (fun z hz => hHs z (hz.trans h1.le))
      have e : ∑ k ∈ s, c k * (fun x => φ x - σ * (a - x)) (u k)
          = ∑ k ∈ s, c k * φ (u k) - σ * ∑ k ∈ s, c k * max (a - u k) 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [max_eq_left (sub_nonneg.mpr (hle' k hk))]; ring
      rw [e] at hIH
      linarith [mul_nonneg hσ (hHs a le_rfl)]

/-- **Lemma 1, eq. (9), finite form.**  For a separated source and a kernel `φ` that is convex,
antitone and nonnegative on `[d, ∞)`, every finite part of the source is dominated by every
sufficiently long initial segment of the weighted lattice `d·ℕ_{≥1}`. -/
theorem quadrature_finite {ι : Type*} [DecidableEq ι] {t q : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (hsrc : SepSource t q d) {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici d) φ)
    (hanti : AntitoneOn φ (Set.Ici d)) (hnn : ∀ x, d ≤ x → 0 ≤ φ x) (F : Finset ι) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      ∑ i ∈ F, q i * φ (t i) ≤ d * ∑ j ∈ range N, φ (((j : ℝ) + 1) * d) := by
  set B : ℝ := ∑ i ∈ F, t i with hB
  have ht_nonneg : ∀ i, 0 ≤ t i := fun i => hd.le.trans (hsrc.d_le i)
  have htB : ∀ i ∈ F, t i ≤ B := fun i hi =>
    Finset.single_le_sum (f := t) (fun j _ => ht_nonneg j) hi
  have hqB : ∑ i ∈ F, q i ≤ B := Finset.sum_le_sum fun i _ => hsrc.q_le i
  refine ⟨⌈B / d⌉₊ + 1, fun N hN => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hNd : B ≤ ((M : ℝ) + 1) * d := by
    have h1 : B / d ≤ (M : ℝ) + 1 := by
      have h2 : (⌈B / d⌉₊ : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast hN
      linarith [Nat.le_ceil (B / d)]
    rwa [div_le_iff₀ hd] at h1
  set a : ℝ := ((M : ℝ) + 1) * d with ha
  have hda : d ≤ a := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  -- nodes: source points (weights `-q`) and lattice points (weights `d`)
  set u : ι ⊕ ℕ → ℝ := Sum.elim t (fun j => ((j : ℝ) + 1) * d) with hu
  set c : ι ⊕ ℕ → ℝ := Sum.elim (fun i => -q i) (fun _ => d) with hc
  have hlat_le : ∀ j ∈ range (M + 1), ((j : ℝ) + 1) * d ≤ a := by
    intro j hj
    have : (j : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_right (by linarith) hd.le
  have hlat_ge : ∀ j : ℕ, d ≤ ((j : ℝ) + 1) * d := by
    intro j
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have key := discrete_convex_nonneg u c (F.disjSum (range (M + 1))) (fun x => φ x - φ a) d a
    ⟨Sum.inr M, Finset.inr_mem_disjSum.mpr (Finset.self_mem_range_succ M), by simp [hu, ha]⟩
    (by
      rintro (i | j) hk
      · exact hsrc.d_le i
      · exact hlat_ge j)
    (by
      rintro (i | j) hk
      · exact (htB i (Finset.inl_mem_disjSum.mp hk)).trans hNd
      · exact hlat_le j (Finset.inr_mem_disjSum.mp hk))
    (by
      refine ⟨convex_Icc _ _, fun x hx y hy α β hα hβ hαβ => ?_⟩
      have := hconv.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hα hβ hαβ
      simp only [smul_eq_mul] at this ⊢
      have e : α * (φ x - φ a) + β * (φ y - φ a) = α * φ x + β * φ y - φ a := by
        linear_combination (-φ a) * hαβ
      rw [e]; linarith)
    (by simp)
    (by
      rintro (i | j) hk
      · exact sub_nonneg.mpr (hanti (Set.mem_Ici.mpr (hsrc.d_le i)) (Set.mem_Ici.mpr hda)
          ((htB i (Finset.inl_mem_disjSum.mp hk)).trans hNd))
      · exact sub_nonneg.mpr (hanti (Set.mem_Ici.mpr (hlat_ge j)) (Set.mem_Ici.mpr hda)
          (hlat_le j (Finset.inr_mem_disjSum.mp hk))))
    (by
      intro z hz
      rw [Finset.sum_disjSum]
      simp only [hu, hc, Sum.elim_inl, Sum.elim_inr]
      have hT := tri_quadrature hd hsrc F z
      have hW : d ^ 2 * W (z / d - 1) = ∑ j ∈ range (M + 1), d * max (z - ((j : ℝ) + 1) * d) 0 := by
        have hzN : z / d - 1 ≤ ((M + 1 : ℕ) : ℝ) := by
          have : z / d ≤ (M : ℝ) + 1 := by rw [div_le_iff₀ hd]; exact hz
          push_cast; linarith
        rw [W_eq_sum (M + 1) hzN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sq, mul_assoc, mul_max_of_nonneg _ _ hd.le, mul_zero]
        congr 2
        field_simp
        ring
      rw [hW] at hT
      have e : ∑ i ∈ F, -q i * max (z - t i) 0 = -∑ i ∈ F, q i * max (z - t i) 0 := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]; linarith)
  rw [Finset.sum_disjSum] at key
  simp only [hu, hc, Sum.elim_inl, Sum.elim_inr] at key
  have e1 : ∑ i ∈ F, -q i * (φ (t i) - φ a)
      = -∑ i ∈ F, q i * φ (t i) + φ a * ∑ i ∈ F, q i := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ j ∈ range (M + 1), d * (φ (((j : ℝ) + 1) * d) - φ a)
      = d * ∑ j ∈ range (M + 1), φ (((j : ℝ) + 1) * d) - φ a * a := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul, ha]; push_cast; ring
  rw [e1, e2] at key
  have hφa : 0 ≤ φ a := hnn a hda
  nlinarith [mul_nonneg hφa (sub_nonneg.mpr (hqB.trans hNd))]

/-- **Lemma 1, eq. (9), countable form**: `∑ q_i φ(t_i) ≤ d ∑_{j ≥ 1} φ(j d)`. -/
theorem quadrature_tsum {ι : Type*} [DecidableEq ι] {t q : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (hsrc : SepSource t q d) {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici d) φ)
    (hanti : AntitoneOn φ (Set.Ici d)) (hnn : ∀ x, d ≤ x → 0 ≤ φ x)
    (hsum : Summable fun j : ℕ => φ (((j : ℝ) + 1) * d)) :
    Summable (fun i => q i * φ (t i)) ∧
      ∑' i, q i * φ (t i) ≤ d * ∑' j : ℕ, φ (((j : ℝ) + 1) * d) := by
  have hlat : ∀ j : ℕ, 0 ≤ φ (((j : ℝ) + 1) * d) := by
    intro j
    refine hnn _ ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hterm : 0 ≤ fun i => q i * φ (t i) := fun i =>
    mul_nonneg (hsrc.q_pos i).le (hnn _ (hsrc.d_le i))
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, q i * φ (t i) ≤ d * ∑' j : ℕ, φ (((j : ℝ) + 1) * d) := by
    intro F
    obtain ⟨N0, hN0⟩ := quadrature_finite hd hsrc hconv hanti hnn F
    refine (hN0 N0 le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    exact hsum.sum_le_tsum _ fun j _ => hlat j
  exact ⟨summable_of_sum_le hterm hfin, Real.tsum_le_of_sum_le hterm hfin⟩

end Chenciner
