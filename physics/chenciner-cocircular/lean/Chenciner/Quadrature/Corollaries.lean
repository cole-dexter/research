/-
Two corollaries of Lemma 1: the exponential kernel (used for the equality case, Section 8 and
Appendix B of the paper) and the monotonicity of the lattice sums `d ↦ d ∑_{j≥1} φ(j d)`
(the paper's "`R(0, s)` is nonincreasing in `s`", used for the finite-period correction).
-/
import Chenciner.Quadrature.Lemma1
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators
open Finset

namespace Chenciner

/-- A lattice `d'·ℕ_{≥1}` with masses `d'` is a separated source at any distance `d ≤ d'`. -/
theorem sepSource_lattice {d d' : ℝ} (hd : 0 < d) (hdd : d ≤ d') :
    SepSource (fun j : ℕ => ((j : ℝ) + 1) * d') (fun _ => d') d := by
  have hd' : 0 < d' := lt_of_lt_of_le hd hdd
  have hge : ∀ j : ℕ, d' ≤ ((j : ℝ) + 1) * d' := by
    intro j
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  refine ⟨fun _ => hd', hge, fun j => hdd.trans (hge j), fun i j hij => ?_⟩
  rw [max_self]
  have e : ((i : ℝ) + 1) * d' - ((j : ℝ) + 1) * d' = ((i : ℝ) - j) * d' := by ring
  have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
  have h3 : (1 : ℝ) ≤ |(i : ℝ) - j| := by simpa [Int.cast_abs] using h2
  rw [e, abs_mul, abs_of_pos hd']
  exact le_mul_of_one_le_left hd'.le h3

/-- **B12.** For `φ` convex, antitone and nonnegative on `[d, ∞)`, the weighted lattice sum
`d ↦ d ∑_{j ≥ 1} φ(j d)` is nonincreasing: Lemma 1 with a coarser lattice as source. -/
theorem lattice_sum_antitone {φ : ℝ → ℝ} {d d' : ℝ} (hd : 0 < d) (hdd : d ≤ d')
    (hconv : ConvexOn ℝ (Set.Ici d) φ) (hanti : AntitoneOn φ (Set.Ici d))
    (hnn : ∀ x, d ≤ x → 0 ≤ φ x) (hsum : Summable fun j : ℕ => φ (((j : ℝ) + 1) * d)) :
    Summable (fun j : ℕ => φ (((j : ℝ) + 1) * d')) ∧
      d' * ∑' j : ℕ, φ (((j : ℝ) + 1) * d') ≤ d * ∑' j : ℕ, φ (((j : ℝ) + 1) * d) := by
  have hd' : 0 < d' := lt_of_lt_of_le hd hdd
  obtain ⟨h1, h2⟩ := quadrature_tsum hd (sepSource_lattice hd hdd) hconv hanti hnn hsum
  refine ⟨(summable_mul_left_iff hd'.ne').mp h1, ?_⟩
  rwa [tsum_mul_left] at h2

/-- **B11.** Lemma 1 for the exponential kernel: `∑ q_i e^{-s t_i} ≤ d / (e^{sd} - 1)`. -/
theorem quadrature_exp {ι : Type*} [DecidableEq ι] {t q : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (hsrc : SepSource t q d) {s : ℝ} (hs : 0 < s) :
    Summable (fun i => q i * Real.exp (-(s * t i))) ∧
      ∑' i, q i * Real.exp (-(s * t i)) ≤ d / (Real.exp (s * d) - 1) := by
  have hconv : ConvexOn ℝ (Set.Ici d) (fun x : ℝ => Real.exp (-(s * x))) := by
    refine ⟨convex_Ici d, fun x _ y _ a b ha hb hab => ?_⟩
    have := convexOn_exp.2 (Set.mem_univ (-(s * x))) (Set.mem_univ (-(s * y))) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : -(s * (a * x + b * y)) = a * -(s * x) + b * -(s * y) := by ring
    rw [e]; exact this
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-(s * x))) (Set.Ici d) := by
    intro x _ y _ hxy
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hnn : ∀ x, d ≤ x → 0 ≤ Real.exp (-(s * x)) := fun x _ => (Real.exp_pos _).le
  set r : ℝ := Real.exp (-(s * d)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have : Real.exp (-(s * d)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    rw [Real.exp_zero] at this
    exact this
  have hterm : ∀ j : ℕ, Real.exp (-(s * (((j : ℝ) + 1) * d))) = r * r ^ j := by
    intro j
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hgeo : HasSum (fun j : ℕ => Real.exp (-(s * (((j : ℝ) + 1) * d)))) (r * (1 - r)⁻¹) := by
    simp only [hterm]
    exact (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
  obtain ⟨h1, h2⟩ := quadrature_tsum hd hsrc hconv hanti hnn hgeo.summable
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [hgeo.tsum_eq]
  have hE : Real.exp (s * d) * r = 1 := by rw [hr, ← Real.exp_add]; simp
  have hE1 : 1 < Real.exp (s * d) := by
    have : Real.exp 0 < Real.exp (s * d) := Real.exp_lt_exp.mpr (by positivity)
    rw [Real.exp_zero] at this
    exact this
  have h1r : 0 < 1 - r := by linarith
  have hEm : 0 < Real.exp (s * d) - 1 := by linarith
  have key : r * (1 - r)⁻¹ = 1 / (Real.exp (s * d) - 1) := by
    rw [← div_eq_mul_inv, div_eq_div_iff h1r.ne' hEm.ne']
    linear_combination hE
  rw [key, mul_one_div]

end Chenciner
