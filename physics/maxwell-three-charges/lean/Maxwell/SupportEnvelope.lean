/-
Maxwell's conjecture for three point charges: anti-periodic support envelopes with at most three
sign changes are embedded (the "tricuspid lemma").

Let `h : ℝ → ℝ` be `C²` with `h (θ + π) = -h θ`, let `ρ = h + h''`, and let
`Γ θ = h θ • (cos θ, sin θ) + h' θ • (-sin θ, cos θ)` be the envelope of the lines
`{y | y ⬝ (cos θ, sin θ) = h θ}`.  If `ρ` vanishes identically on no interval and admits no five
points `x₀ < ⋯ < x₄` with `x₄ - x₀ < π` at which its sign alternates, then `Γ a = Γ b` only if
`b - a ∈ π ℤ`: the closed curve `Γ : ℝ / π ℤ → ℝ²` is simple.

This is Lemma 8.1 of S. Kintali, *A Sharp Maxwell Bound for Three Point Charges* (preprint,
1 August 2026), whose formulation of the hypothesis (alternation number at most three) we follow,
and Lemma 4.1 of Dexter–Fable (December 2026).

Authors of this file: Cole Dexter, Fable 5.2
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real Set intervalIntegral

namespace Maxwell

/-- The envelope (hedgehog) with support function `h` and derivative `h'`:
`Γ θ = h θ • (cos θ, sin θ) + h' θ • (-sin θ, cos θ)`. -/
noncomputable def envelope (h h' : ℝ → ℝ) (θ : ℝ) : ℝ × ℝ :=
  (h θ * cos θ - h' θ * sin θ, h θ * sin θ + h' θ * cos θ)

/-- A continuous function which is nonnegative on `(a, b)` and has zero integral vanishes on
`(a, b)`. -/
theorem eq_zero_of_integral_eq_zero_of_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) (hI : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Ioo a b, f x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx, hfx⟩ := hne
  have hpos : 0 < f x := lt_of_le_of_ne (h0 x hx) (Ne.symm hfx)
  have hcl : ∀ y ∈ Icc a b, 0 ≤ f y := by
    intro y hy
    have hy' : y ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    exact le_on_closure (f := fun _ => (0 : ℝ)) (g := f) h0 continuousOn_const hf.continuousOn hy'
  have := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ => (0 : ℝ))
    (g := f) hab continuousOn_const hf.continuousOn
    (fun y hy => hcl y (Ioc_subset_Icc_self hy)) ⟨x, Ioo_subset_Icc_self hx, hpos⟩
  rw [hI] at this
  simp at this

/-- If `ρ` is orthogonal to `sin` and `cos` on `[a, b]`, it is orthogonal to every
`s ↦ sin (c - s)`. -/
theorem integral_mul_sin_sub_eq_zero {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b : ℝ}
    (hs : ∫ s in a..b, ρ s * sin s = 0) (hc : ∫ s in a..b, ρ s * cos s = 0) (c : ℝ) :
    ∫ s in a..b, ρ s * sin (c - s) = 0 := by
  have h1 : (fun s => ρ s * sin (c - s)) =
      fun s => sin c * (ρ s * cos s) - cos c * (ρ s * sin s) := by
    funext s; rw [sin_sub]; ring
  have i1 : IntervalIntegrable (fun s => sin c * (ρ s * cos s)) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun s => sin c * (ρ s * cos s)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => cos c * (ρ s * sin s)) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun s => cos c * (ρ s * sin s)).intervalIntegrable _ _
  rw [h1, integral_sub i1 i2, integral_const_mul, integral_const_mul, hs, hc]
  simp

/-- Auxiliary: no continuous `ρ` orthogonal to `sin` and `cos` on an interval of length `< π`
can take a positive value before a negative value without alternating three times. -/
theorem alternation_aux {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b : ℝ} (hab : a < b)
    (hlen : b - a < π) (hs : ∫ s in a..b, ρ s * sin s = 0) (hc : ∫ s in a..b, ρ s * cos s = 0)
    (hno : ∀ x0 x1 x2 : ℝ, a < x0 → x0 < x1 → x1 < x2 → x2 < b →
      ¬ (ρ x0 * ρ x1 < 0 ∧ ρ x1 * ρ x2 < 0))
    {p n : ℝ} (hp : p ∈ Ioo a b) (hn : n ∈ Ioo a b) (hpn : p < n) (hρp : 0 < ρ p)
    (hρn : ρ n < 0) : False := by
  set S : Set ℝ := {s | s ∈ Ioo a b ∧ 0 < ρ s} with hS
  have hSne : S.Nonempty := ⟨p, hp, hρp⟩
  have hSbdd : BddAbove S := ⟨b, fun s hs => hs.1.2.le⟩
  set c : ℝ := sSup S with hcdef
  have hpc : p ≤ c := le_csSup hSbdd ⟨hp, hρp⟩
  have hcb : c ≤ b := csSup_le hSne fun s hs => hs.1.2.le
  have hright : ∀ s ∈ Ioo a b, c < s → ρ s ≤ 0 := by
    intro s hs hcs
    by_contra hpos
    push Not at hpos
    exact absurd (le_csSup hSbdd ⟨hs, hpos⟩) (not_le.mpr hcs)
  have hleft : ∀ s ∈ Ioo a b, s < c → 0 ≤ ρ s := by
    intro s hs hsc
    by_contra hneg
    push Not at hneg
    obtain ⟨p', hp'S, hsp'⟩ := exists_lt_of_lt_csSup hSne hsc
    rcases lt_trichotomy p s with h | h | h
    · exact hno p s p' hp.1 h hsp' hp'S.1.2
        ⟨mul_neg_of_pos_of_neg hρp hneg, mul_neg_of_neg_of_pos hneg hp'S.2⟩
    · rw [h] at hρp; exact lt_asymm hρp hneg
    · exact hno s p n hs.1 h hpn hn.2
        ⟨mul_neg_of_neg_of_pos hneg hρp, mul_neg_of_pos_of_neg hρp hρn⟩
  have hf0 : ∀ s ∈ Ioo a b, 0 ≤ ρ s * sin (c - s) := by
    intro s hs
    rcases lt_trichotomy s c with h | h | h
    · exact mul_nonneg (hleft s hs h)
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.1])).le
    · simp [h]
    · have h1 : sin (c - s) < 0 :=
        sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hs.2, hpc, hp.1])
      exact mul_nonneg_of_nonpos_of_nonpos (hright s hs h) h1.le
  have hzero := eq_zero_of_integral_eq_zero_of_nonneg hab
    (by fun_prop : Continuous fun s => ρ s * sin (c - s)) hf0
    (integral_mul_sin_sub_eq_zero hρ hs hc c)
  rcases lt_or_ge c n with h | h
  · have h1 : sin (c - n) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hn.2, hpc, hp.1])
    have := hzero n hn
    exact (mul_pos_of_neg_of_neg hρn h1).ne' this
  · have h1 : 0 < sin (c - p) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hp.1])
    have := hzero p hp
    exact (mul_pos hρp h1).ne' this

/-- **Key claim.**  Let `ρ` be continuous, orthogonal to `sin` and `cos` on an interval `[a, b]`
of length less than `π`, and not identically zero on `(a, b)`.  Then the sign of `ρ` alternates
at least twice in `(a, b)`. -/
theorem exists_three_alternating {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b : ℝ} (hab : a < b)
    (hlen : b - a < π) (hs : ∫ s in a..b, ρ s * sin s = 0) (hc : ∫ s in a..b, ρ s * cos s = 0)
    (hnz : ∃ s ∈ Ioo a b, ρ s ≠ 0) :
    ∃ x0 x1 x2 : ℝ, a < x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < b ∧
      ρ x0 * ρ x1 < 0 ∧ ρ x1 * ρ x2 < 0 := by
  by_contra hcon
  have hno : ∀ x0 x1 x2 : ℝ, a < x0 → x0 < x1 → x1 < x2 → x2 < b →
      ¬ (ρ x0 * ρ x1 < 0 ∧ ρ x1 * ρ x2 < 0) := by
    intro x0 x1 x2 h0 h1 h2 h3 h4
    exact hcon ⟨x0, x1, x2, h0, h1, h2, h3, h4.1, h4.2⟩
  -- the weight `sin (m + π / 2 - s)` is positive on `(a, b)`
  set m : ℝ := (a + b) / 2 + π / 2 with hm
  have hw : ∀ s ∈ Ioo a b, 0 < sin (m - s) := fun s hs =>
    sin_pos_of_pos_of_lt_pi (by rw [hm]; linarith [hs.1, hs.2])
      (by rw [hm]; linarith [hs.1, hs.2])
  have hI := integral_mul_sin_sub_eq_zero hρ hs hc m
  -- `ρ` takes a positive value
  have hp : ∃ p ∈ Ioo a b, 0 < ρ p := by
    by_contra hnp
    push Not at hnp
    have hI' : ∫ s in a..b, -(ρ s * sin (m - s)) = 0 := by
      rw [intervalIntegral.integral_neg, hI, neg_zero]
    have hz := eq_zero_of_integral_eq_zero_of_nonneg hab
      (by fun_prop : Continuous fun s => -(ρ s * sin (m - s)))
      (fun s hs => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hnp s hs) (hw s hs).le)) hI'
    obtain ⟨s, hs, hρs⟩ := hnz
    have := hz s hs
    rw [neg_eq_zero, mul_eq_zero] at this
    exact this.elim hρs (hw s hs).ne'
  -- `ρ` takes a negative value
  have hn : ∃ n ∈ Ioo a b, ρ n < 0 := by
    by_contra hnn
    push Not at hnn
    have hz := eq_zero_of_integral_eq_zero_of_nonneg hab
      (by fun_prop : Continuous fun s => ρ s * sin (m - s))
      (fun s hs => mul_nonneg (hnn s hs) (hw s hs).le) hI
    obtain ⟨s, hs, hρs⟩ := hnz
    have := hz s hs
    rw [mul_eq_zero] at this
    exact this.elim hρs (hw s hs).ne'
  obtain ⟨p, hpm, hρp⟩ := hp
  obtain ⟨n, hnm, hρn⟩ := hn
  rcases lt_trichotomy p n with h | h | h
  · exact alternation_aux hρ hab hlen hs hc hno hpm hnm h hρp hρn
  · rw [h] at hρp; exact lt_asymm hρp hρn
  · -- apply the auxiliary lemma to `-ρ`
    refine alternation_aux (ρ := fun s => -ρ s) hρ.neg hab hlen ?_ ?_ ?_ hnm hpm h
      (by simpa using hρn) (by simpa using hρp)
    · simp only [neg_mul]; rw [intervalIntegral.integral_neg, hs, neg_zero]
    · simp only [neg_mul]; rw [intervalIntegral.integral_neg, hc, neg_zero]
    · intro x0 x1 x2 h0 h1 h2 h3 h4
      exact hno x0 x1 x2 h0 h1 h2 h3 (by simpa using h4)

section Envelope

variable {h h' h'' : ℝ → ℝ}

/-- The increment of the envelope is `(-∫ ρ sin, ∫ ρ cos)` with `ρ = h + h''`. -/
theorem envelope_sub (hh : ∀ θ, HasDerivAt h (h' θ) θ) (hh' : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hcont : Continuous h'') (a b : ℝ) :
    (∫ s in a..b, (h s + h'' s) * sin s) = -((envelope h h' b).1 - (envelope h h' a).1) ∧
    (∫ s in a..b, (h s + h'' s) * cos s) = (envelope h h' b).2 - (envelope h h' a).2 := by
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hh θ).continuousAt
  constructor
  · have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun θ => -(h θ * cos θ - h' θ * sin θ))
        ((h x + h'' x) * sin x) x := by
      intro x _
      have h3 : HasDerivAt (fun θ => -(h θ * cos θ - h' θ * sin θ))
          (-(h' x * cos x + h x * (-sin x) - (h'' x * sin x + h' x * cos x))) x :=
        (((hh x).mul (hasDerivAt_cos x)).sub ((hh' x).mul (hasDerivAt_sin x))).neg
      exact h3.congr_deriv (by ring)
    have := integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s => (h s + h'' s) * sin s).intervalIntegrable _ _)
    rw [this]; simp only [envelope]; ring
  · have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun θ => h θ * sin θ + h' θ * cos θ)
        ((h x + h'' x) * cos x) x := by
      intro x _
      have h3 : HasDerivAt (fun θ => h θ * sin θ + h' θ * cos θ)
          (h' x * sin x + h x * cos x + (h'' x * cos x + h' x * (-sin x))) x :=
        ((hh x).mul (hasDerivAt_sin x)).add ((hh' x).mul (hasDerivAt_cos x))
      exact h3.congr_deriv (by ring)
    have := integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s => (h s + h'' s) * cos s).intervalIntegrable _ _)
    rw [this]; simp only [envelope]

/-- The derivative of an anti-periodic function is anti-periodic. -/
theorem deriv_antiperiodic (hh : ∀ θ, HasDerivAt h (h' θ) θ) (hanti : ∀ θ, h (θ + π) = -h θ)
    (θ : ℝ) : h' (θ + π) = -h' θ := by
  have h1 : HasDerivAt (fun t => h (t + π)) (h' (θ + π)) θ := (hh (θ + π)).comp_add_const θ π
  have h2 : HasDerivAt (fun t => h (t + π)) (-h' θ) θ := by
    have : (fun t => h (t + π)) = fun t => -h t := funext hanti
    rw [this]; exact (hh θ).neg
  exact h1.unique h2

/-- The envelope of an anti-periodic support function is `π`-periodic. -/
theorem envelope_add_pi (hh : ∀ θ, HasDerivAt h (h' θ) θ) (hanti : ∀ θ, h (θ + π) = -h θ)
    (θ : ℝ) : envelope h h' (θ + π) = envelope h h' θ := by
  simp only [envelope, hanti, deriv_antiperiodic hh hanti, cos_add_pi, sin_add_pi]
  ext <;> simp

theorem envelope_add_nat_mul_pi (hh : ∀ θ, HasDerivAt h (h' θ) θ)
    (hanti : ∀ θ, h (θ + π) = -h θ) (θ : ℝ) (n : ℕ) :
    envelope h h' (θ + n * π) = envelope h h' θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : θ + ((n + 1 : ℕ) : ℝ) * π = (θ + n * π) + π := by push_cast; ring
    rw [this, envelope_add_pi hh hanti, ih]

theorem envelope_add_int_mul_pi (hh : ∀ θ, HasDerivAt h (h' θ) θ)
    (hanti : ∀ θ, h (θ + π) = -h θ) (θ : ℝ) (k : ℤ) :
    envelope h h' (θ + k * π) = envelope h h' θ := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using envelope_add_nat_mul_pi hh hanti θ n
  · have := envelope_add_nat_mul_pi hh hanti (θ + ((-(n : ℤ) : ℤ) : ℝ) * π) n
    rw [← this]; congr 1; push_cast; ring

/-- Core of the tricuspid lemma: no coincidence `Γ a = Γ b` with `a < b < a + π`. -/
theorem envelope_ne_of_lt (hh : ∀ θ, HasDerivAt h (h' θ) θ) (hh' : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hcont : Continuous h'') (hanti : ∀ θ, h (θ + π) = -h θ)
    (hnz : ∀ c d : ℝ, c < d → ∃ s ∈ Ioo c d, h s + h'' s ≠ 0)
    (halt : ∀ x0 x1 x2 x3 x4 : ℝ, x0 < x1 → x1 < x2 → x2 < x3 → x3 < x4 → x4 - x0 < π →
      ¬ ((h x0 + h'' x0) * (h x1 + h'' x1) < 0 ∧ (h x1 + h'' x1) * (h x2 + h'' x2) < 0 ∧
         (h x2 + h'' x2) * (h x3 + h'' x3) < 0 ∧ (h x3 + h'' x3) * (h x4 + h'' x4) < 0))
    {a b : ℝ} (hab : a < b) (hba : b < a + π) : envelope h h' a ≠ envelope h h' b := by
  intro heq
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hh θ).continuousAt
  have hρ : Continuous fun s => h s + h'' s := hhc.add hcont
  have heq' : envelope h h' b = envelope h h' (a + π) := by
    rw [envelope_add_pi hh hanti, heq]
  obtain ⟨e1, e2⟩ := envelope_sub hh hh' hcont a b
  obtain ⟨f1, f2⟩ := envelope_sub hh hh' hcont b (a + π)
  rw [heq] at e1 e2
  rw [heq'] at f1 f2
  simp only [sub_self, neg_zero] at e1 e2 f1 f2
  obtain ⟨x0, x1, x2, hx0, hx01, hx12, hx2, s01, s12⟩ :=
    exists_three_alternating hρ hab (by linarith) e1 e2 (hnz a b hab)
  obtain ⟨y0, y1, y2, hy0, hy01, hy12, hy2, t01, t12⟩ :=
    exists_three_alternating hρ hba (by linarith) f1 f2 (hnz b (a + π) hba)
  by_cases hsgn : (h x2 + h'' x2) * (h y0 + h'' y0) < 0
  · exact halt x0 x1 x2 y0 y1 hx01 hx12 (by linarith) hy01 (by linarith) ⟨s01, s12, hsgn, t01⟩
  · refine halt x0 x1 x2 y1 y2 hx01 hx12 (by linarith) hy12 (by linarith) ⟨s01, s12, ?_, t12⟩
    -- `ρ x2` and `ρ y0` are nonzero of the same sign, and `ρ y0 * ρ y1 < 0`
    have hx2ne : h x2 + h'' x2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at s12; exact lt_irrefl _ s12
    have hy0ne : h y0 + h'' y0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at t01; exact lt_irrefl _ t01
    have hpos : 0 < (h x2 + h'' x2) * (h y0 + h'' y0) :=
      lt_of_le_of_ne (not_lt.mp hsgn) (Ne.symm (mul_ne_zero hx2ne hy0ne))
    have hsq : 0 < (h y0 + h'' y0) ^ 2 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hcon hsq.le, mul_pos hpos (neg_pos.mpr t01)]

/-- **Tricuspid lemma / support-envelope lemma** (Kintali, Lemma 8.1; Dexter–Fable, Lemma 4.1).
Let `h` be twice differentiable with continuous second derivative `h''` and anti-periodic:
`h (θ + π) = -h θ`.  Put `ρ = h + h''`.  Assume that `ρ` vanishes identically on no open
interval, and that there are no five points `x₀ < x₁ < x₂ < x₃ < x₄` with `x₄ - x₀ < π` at which
the sign of `ρ` alternates (i.e. the alternation number of `ρ` on every open interval of length
`π` is at most three).  Then the envelope `Γ` descends to an injective map on `ℝ / π ℤ`:
`Γ a = Γ b` if and only if `b - a` is an integer multiple of `π`. -/
theorem envelope_eq_iff (hh : ∀ θ, HasDerivAt h (h' θ) θ) (hh' : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hcont : Continuous h'') (hanti : ∀ θ, h (θ + π) = -h θ)
    (hnz : ∀ c d : ℝ, c < d → ∃ s ∈ Ioo c d, h s + h'' s ≠ 0)
    (halt : ∀ x0 x1 x2 x3 x4 : ℝ, x0 < x1 → x1 < x2 → x2 < x3 → x3 < x4 → x4 - x0 < π →
      ¬ ((h x0 + h'' x0) * (h x1 + h'' x1) < 0 ∧ (h x1 + h'' x1) * (h x2 + h'' x2) < 0 ∧
         (h x2 + h'' x2) * (h x3 + h'' x3) < 0 ∧ (h x3 + h'' x3) * (h x4 + h'' x4) < 0))
    (a b : ℝ) : envelope h h' a = envelope h h' b ↔ ∃ k : ℤ, b = a + k * π := by
  constructor
  · intro heq
    set k : ℤ := ⌊(b - a) / π⌋ with hk
    refine ⟨k, ?_⟩
    have h1 : (k : ℝ) ≤ (b - a) / π := Int.floor_le _
    have h2 : (b - a) / π < k + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ pi_pos] at h1
    rw [div_lt_iff₀ pi_pos] at h2
    set b' : ℝ := b + ((-k : ℤ) : ℝ) * π with hb'
    have hb'eq : envelope h h' b' = envelope h h' b := envelope_add_int_mul_pi hh hanti b (-k)
    have hb'v : b' = b - k * π := by rw [hb']; push_cast; ring
    rcases eq_or_lt_of_le (show a ≤ b' by rw [hb'v]; linarith) with h3 | h3
    · rw [hb'v] at h3; linarith
    · exact absurd (heq.trans hb'eq.symm)
        (envelope_ne_of_lt hh hh' hcont hanti hnz halt h3 (by rw [hb'v]; linarith))
  · rintro ⟨k, rfl⟩
    exact (envelope_add_int_mul_pi hh hanti a k).symm

/-- A continuous function changes sign only across a zero. -/
theorem exists_zero_of_mul_neg {ρ : ℝ → ℝ} (hρ : Continuous ρ) {x y : ℝ} (hxy : x < y)
    (hsgn : ρ x * ρ y < 0) : ∃ z ∈ Ioo x y, ρ z = 0 := by
  rcases mul_neg_iff.mp hsgn with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact intermediate_value_Ioo' hxy.le hρ.continuousOn ⟨hy, hx⟩
  · exact intermediate_value_Ioo hxy.le hρ.continuousOn ⟨hx, hy⟩

/-- **Tricuspid lemma, zero-counting form.**  If `ρ = h + h''` vanishes identically on no open
interval and has no four zeros `z₀ < z₁ < z₂ < z₃` with `z₃ - z₀ < π` (for instance, if it has
exactly three zeros in each half-open period, as for a front with three cusps), then the envelope
is injective on `ℝ / π ℤ`. -/
theorem envelope_eq_iff_of_zeros (hh : ∀ θ, HasDerivAt h (h' θ) θ)
    (hh' : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hcont : Continuous h'') (hanti : ∀ θ, h (θ + π) = -h θ)
    (hnz : ∀ c d : ℝ, c < d → ∃ s ∈ Ioo c d, h s + h'' s ≠ 0)
    (hzeros : ∀ z0 z1 z2 z3 : ℝ, z0 < z1 → z1 < z2 → z2 < z3 → z3 - z0 < π →
      ¬ (h z0 + h'' z0 = 0 ∧ h z1 + h'' z1 = 0 ∧ h z2 + h'' z2 = 0 ∧ h z3 + h'' z3 = 0))
    (a b : ℝ) : envelope h h' a = envelope h h' b ↔ ∃ k : ℤ, b = a + k * π := by
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hh θ).continuousAt
  have hρ : Continuous fun s => h s + h'' s := hhc.add hcont
  refine envelope_eq_iff hh hh' hcont hanti hnz ?_ a b
  intro x0 x1 x2 x3 x4 h01 h12 h23 h34 hlen ⟨s0, s1, s2, s3⟩
  obtain ⟨z0, hz0, e0⟩ := exists_zero_of_mul_neg hρ h01 s0
  obtain ⟨z1, hz1, e1⟩ := exists_zero_of_mul_neg hρ h12 s1
  obtain ⟨z2, hz2, e2⟩ := exists_zero_of_mul_neg hρ h23 s2
  obtain ⟨z3, hz3, e3⟩ := exists_zero_of_mul_neg hρ h34 s3
  exact hzeros z0 z1 z2 z3 (hz0.2.trans hz1.1) (hz1.2.trans hz2.1) (hz2.2.trans hz3.1)
    (by linarith [hz0.1, hz3.2]) ⟨e0, e1, e2, e3⟩

end Envelope

end Maxwell
