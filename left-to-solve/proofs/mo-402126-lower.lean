import Mathlib

-- The statement definitions come from Left to Solve PR 181666, Apache 2.0.
-- The proof of speed_lower and supporting lemmas are by Cole Dexter and GPT-6.
/-! [Left to Solve](https://lefttosolve.com/p/mo-402126)
· [MathOverflow 402126](https://mathoverflow.net/questions/402126)
· [Original puzzle](https://puzzling.stackexchange.com/questions/111335/reunite-the-stars)

For N ≥ 2 stars initially at unit distance in equally spaced outward directions,
the conjectured infimum speed of the guardian is N − 1. This specializes to 3
for the original four cardinal directions. Motion is described by integrable
velocity controls so that trajectories remain continuous if the guardian
switches infinitely often before the reunion time. -/

namespace OMA.S_mo_402126

open MeasureTheory

abbrev Plane := ℝ × ℝ

noncomputable def outwardDirection {n : ℕ} (i : Fin n) : Plane :=
  let angle := 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
  (Real.cos angle, Real.sin angle)

noncomputable def starVelocity {n : ℕ} (guardianVelocity : ℝ → Plane)
    (carrying : ℝ → Option (Fin n)) (i : Fin n) (t : ℝ) : Plane :=
  if carrying t = some i then guardianVelocity t else outwardDirection i

noncomputable def guardianPosition (velocity : ℝ → Plane) (t : ℝ) : Plane :=
  ∫ s in (0 : ℝ)..t, velocity s

noncomputable def starPosition {n : ℕ} (guardianVelocity : ℝ → Plane)
    (carrying : ℝ → Option (Fin n)) (i : Fin n) (t : ℝ) : Plane :=
  outwardDirection i + (∫ s in (0 : ℝ)..t, starVelocity guardianVelocity carrying i s)

def canReunite (n : ℕ) (speed : ℝ) : Prop :=
  0 ≤ speed ∧
  ∃ (T : ℝ) (guardianVelocity : ℝ → Plane) (carrying : ℝ → Option (Fin n)),
    0 < T ∧
    IntervalIntegrable guardianVelocity volume 0 T ∧
    (∀ i, IntervalIntegrable (starVelocity guardianVelocity carrying i) volume 0 T) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (guardianVelocity t).1^2 + (guardianVelocity t).2^2 = speed^2) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i, carrying t = some i →
      starPosition guardianVelocity carrying i t = guardianPosition guardianVelocity t) ∧
    ∃ meetingPoint : Plane, ∀ i, starPosition guardianVelocity carrying i T = meetingPoint

noncomputable def radial {n : ℕ} (i : Fin n) : Plane →L[ℝ] ℝ :=
  (outwardDirection i).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (outwardDirection i).2 • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma radial_apply {n : ℕ} (i : Fin n) (v : Plane) :
    radial i v = (outwardDirection i).1 * v.1 + (outwardDirection i).2 * v.2 := by
  simp [radial]

lemma radial_unit {n : ℕ} (i : Fin n) : radial i (outwardDirection i) = 1 := by
  rw [radial_apply, ← sq, ← sq]
  exact Real.cos_sq_add_sin_sq _

lemma radial_sum (n : ℕ) (hn : 2 ≤ n) (v : Plane) :
    ∑ i : Fin n, radial i v = 0 := by
  let θ (i : Fin n) := 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
  have hz : (∑ i : Fin n, Complex.exp ((θ i : ℂ) * Complex.I)) = 0 := by
    have h := (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero hn
    rw [← Fin.sum_univ_eq_sum_range] at h
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hc := congrArg Complex.re hz
  have hs := congrArg Complex.im hz
  simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hc
  simp only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] at hs
  simp_rw [radial_apply]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  change (∑ i : Fin n, Real.cos (θ i)) * v.1 + (∑ i : Fin n, Real.sin (θ i)) * v.2 = 0
  rw [hc, hs, zero_mul, zero_mul, add_zero]

lemma radial_lower {n : ℕ} (i : Fin n) (v : Plane) (s : ℝ) (hs : 0 ≤ s)
    (hv : v.1 ^ 2 + v.2 ^ 2 = s ^ 2) : -s ≤ radial i v := by
  let a := (outwardDirection i).1
  let b := (outwardDirection i).2
  have hab : a ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hsq : (a*v.1 + b*v.2)^2 + (a*v.2 - b*v.1)^2 = s^2 := by
    calc
      _ = (a^2+b^2)*(v.1^2+v.2^2) := by ring
      _ = s^2 := by rw [hab, hv, one_mul]
  rw [radial_apply]
  change -s ≤ a * v.1 + b * v.2
  nlinarith [sq_nonneg (a*v.2 - b*v.1)]

lemma radial_velocity_nonneg {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (hslow : s ≤ n - (1:ℝ))
    (v : ℝ → Plane) (c : ℝ → Option (Fin n)) (t : ℝ)
    (hv : (v t).1 ^ 2 + (v t).2 ^ 2 = s ^ 2) :
    0 ≤ ∑ i : Fin n, radial i (starVelocity v c i t) := by
  cases h : c t with
  | none => simp [starVelocity, h, radial_unit]
  | some j =>
    have eq (i : Fin n) :
        radial i (starVelocity v c i t) = 1 + if j = i then radial i (v t) - 1 else 0 := by
      by_cases hi : j = i
      · simp [starVelocity, h, hi]
      · simp [starVelocity, h, hi, radial_unit]
    simp_rw [eq]
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [radial_lower j (v t) s hs hv]

lemma speed_lower : ∀ n : ℕ, 2 ≤ n → ∀ speed, canReunite n speed → (n : ℝ) - 1 < speed := by
  intro n hn speed h
  obtain ⟨hs,T,v,c,hT,_,hint,hv,_,p,hp⟩ := h
  by_contra! hslow
  let f (i : Fin n) (t : ℝ) := radial i (starVelocity v c i t)
  have hf (i : Fin n) : IntervalIntegrable (f i) volume 0 T := by
    have a : IntervalIntegrable (fun t => (starVelocity v c i t).1) volume 0 T :=
      ⟨(hint i).1.fst, (hint i).2.fst⟩
    have b : IntervalIntegrable (fun t => (starVelocity v c i t).2) volume 0 T :=
      ⟨(hint i).1.snd, (hint i).2.snd⟩
    simp only [f, radial_apply]
    exact (a.const_mul _).add (b.const_mul _)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ∑ i : Fin n, f i t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hT.le
    exact hv.mono (fun t ht => radial_velocity_nonneg speed hs hslow v c t ht)
  have hval (i : Fin n) : (∫ t in (0 : ℝ)..T, f i t) = radial i p - 1 := by
    unfold f
    rw [(radial i).intervalIntegral_comp_comm (hint i)]
    have hpi := congrArg (radial i) (hp i)
    rw [starPosition, map_add, radial_unit] at hpi
    linarith
  rw [intervalIntegral.integral_finsetSum (f := f) (fun i _ => hf i)] at hnonneg
  simp_rw [hval] at hnonneg
  rw [Finset.sum_sub_distrib, radial_sum n hn] at hnonneg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hnonneg
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith

end OMA.S_mo_402126
