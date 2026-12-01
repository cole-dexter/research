import Mathlib

/-! # A scalar continuation certificate for the four-copy Werner curve

For the matrix application, `v j` is the average of the squared Frobenius
norms of the partial traces over all subsets of size `j`. In particular
`v 0 = 1` after normalization and `v 4 = |Tr C|²`. The scalar identity holds
without any restrictions on these five numbers.

The analytic nonnegativity of the grouped endpoint tests, the certified
lower bound at `49/100`, and the comparison of the two cut seminorms are
inputs to the numerical implication at the end of the file.
-/

noncomputable section

namespace WernerSharpCurve

abbrev Moments := Fin 5 → ℝ

def energy (v : Moments) (t : ℝ) : ℝ :=
  v 0 - 4*t*v 1 + 6*t^2*v 2 - 4*t^3*v 3 + t^4*v 4

def core (t : ℝ) : ℝ := (1-2*t)*(1-t)^3

def gap (v : Moments) (t : ℝ) : ℝ := energy v t - core t * v 0

def q211 (v : Moments) : ℝ := v 0 - v 1 - v 2 / 4 + v 3 / 2 - v 4 / 8
def q22 (v : Moments) : ℝ := v 0 - v 2 + v 4 / 4
def q4 (v : Moments) : ℝ := v 0 - v 4 / 2

def a (t : ℝ) : ℝ := 4*t*(1+2*t^2)/3
def b (t : ℝ) : ℝ := 4*t*(1-2*t)*(1+2*t)/3
def c (t : ℝ) : ℝ := t*(1-2*t)*(5-8*t)/3
def e (t : ℝ) : ℝ := t*(1-t)*(1-2*t)*(2-3*t)/3

/-- The four grouped partition polynomials, lifted to independent moments. -/
theorem partition_identity (v : Moments) (t : ℝ) :
    gap v t = a t * energy v (1/2) + b t * q211 v + c t * q22 v + e t * q4 v := by
  unfold gap energy core a b c e q211 q22 q4
  ring

theorem coefficients_nonneg (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    0 ≤ a t ∧ 0 ≤ b t ∧ 0 ≤ c t ∧ 0 ≤ e t := by
  have h₁ : 0 ≤ 1-2*t := by linarith
  have h₂ : 0 ≤ 5-8*t := by linarith
  have h₃ : 0 ≤ 1-t := by linarith
  have h₄ : 0 ≤ 2-3*t := by linarith
  unfold a b c e
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- A direct anchor-to-cutoff identity; the unknown four-copy endpoint cancels. -/
theorem anchor_identity (v : Moments) (t u : ℝ) (hu : a u ≠ 0) :
    gap v t = a t / a u * gap v u +
      (b t - a t / a u * b u) * q211 v +
      (c t - a t / a u * c u) * q22 v +
      (e t - a t / a u * e u) * q4 v := by
  rw [partition_identity v t, partition_identity v u]
  field_simp
  ring

/-- Each coefficient ratio is antitone on the physical interval. -/
theorem normalized_coefficients_antitone {t u : ℝ} (ht : 0 < t)
    (htu : t ≤ u) (hu : u ≤ 1/2) :
    b u / a u ≤ b t / a t ∧ c u / a u ≤ c t / a t ∧ e u / a u ≤ e t / a t := by
  have hpos : 0 < u := ht.trans_le htu
  have hsq : t^2 ≤ u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr htu) (by linarith : 0 ≤ u+t)]
  have hz : 0 ≤ 1-2*u := by linarith
  have hones : 0 ≤ 1-u := by linarith
  have hfives : 0 ≤ 5-8*u := by linarith
  have htwos : 0 ≤ 2-3*u := by linarith
  have hbnum : 0 ≤ 1-4*u^2 := by nlinarith [mul_nonneg hz (by linarith : 0 ≤ 1+2*u)]
  have hforms (x : ℝ) (hx : 0 < x) :
      b x / a x = (1-4*x^2)/(1+2*x^2) ∧
      c x / a x = (1-2*x)*(5-8*x)/(4*(1+2*x^2)) ∧
      e x / a x = (1-x)*(1-2*x)*(2-3*x)/(4*(1+2*x^2)) := by
    have hden : 0 < 1+2*x^2 := by positivity
    unfold a b c e
    constructor
    · field_simp
      ring
    constructor <;> field_simp
  obtain ⟨bt, ct, et⟩ := hforms t ht
  obtain ⟨bu, cu, eu⟩ := hforms u hpos
  rw [bt, ct, et, bu, cu, eu]
  have hd : 1 + 2*t^2 ≤ 1 + 2*u^2 := by linarith
  have hdf : 4*(1 + 2*t^2) ≤ 4*(1 + 2*u^2) := by linarith
  have hn : 1-2*u ≤ 1-2*t := by linarith
  refine ⟨div_le_div₀ (by linarith : 0 ≤ 1-4*t^2) (by linarith) (by positivity) hd, ?_, ?_⟩
  · apply div_le_div₀ (mul_nonneg (hz.trans hn) (by linarith : 0 ≤ 5-8*t)) _ (by positivity) hdf
    exact mul_le_mul hn (by linarith) hfives (by linarith)
  · apply div_le_div₀ (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1-t) (hz.trans hn)) (by linarith : 0 ≤ 2-3*t)) _ (by positivity) hdf
    exact mul_le_mul (mul_le_mul (by linarith) hn hz (by linarith))
      (by linarith) htwos (mul_nonneg (by linarith) (by linarith))

/-- If the three grouped tests are nonnegative, the normalized gap decreases
toward the four-copy endpoint, regardless of its unknown sign there. -/
theorem normalized_gap_antitone {t u : ℝ} (v : Moments) (ht : 0 < t)
    (htu : t ≤ u) (hu : u ≤ 1/2) (h211 : 0 ≤ q211 v) (h22 : 0 ≤ q22 v)
    (h4 : 0 ≤ q4 v) : gap v u / a u ≤ gap v t / a t := by
  have ha (x : ℝ) (hx : 0 < x) : 0 < a x := by unfold a; positivity
  obtain ⟨hb, hc, he⟩ := normalized_coefficients_antitone ht htu hu
  have expand (x : ℝ) (hx : 0 < x) :
      gap v x / a x = energy v (1/2) + b x/a x*q211 v + c x/a x*q22 v + e x/a x*q4 v := by
    rw [partition_identity]
    have ha' := (ha x hx).ne'
    field_simp
  rw [expand u (ht.trans_le htu), expand t ht]
  linarith [mul_le_mul_of_nonneg_right hb h211, mul_le_mul_of_nonneg_right hc h22,
    mul_le_mul_of_nonneg_right he h4]

/-- Rational numerical data, recorded with the archive's half-norm convention. -/
def nu : ℝ := 51316621966858282389173 / 38685626227668133590597632
def residualCap : ℝ := 3904771 / 10^15
def epsilon : ℝ := 2064 / 10^11

theorem archive_deficit : core (49/100) - 2 * (nu - residualCap) ≤ epsilon := by
  norm_num [core, nu, residualCap, epsilon]

theorem archive_gap (v : Moments) (hunit : v 0 = 1)
    (hcert : 2 * (nu - residualCap) ≤ energy v (49/100)) :
    -epsilon ≤ gap v (49/100) := by
  unfold gap
  rw [hunit, mul_one]
  linarith [archive_deficit]


def ratio (t : ℝ) : ℝ := a t / a (49/100)
def muB (t : ℝ) : ℝ := b t - ratio t * b (49/100)
def muC (t : ℝ) : ℝ := c t - ratio t * c (49/100)
def muE (t : ℝ) : ℝ := e t - ratio t * e (49/100)
def budget (t : ℝ) : ℝ := ratio t * epsilon
def kappa : ℝ := 1001 / 1000

theorem coefficients_47 :
    ratio (47/100) = 112941 / 120883 ∧
    muB (47/100) = 3008 / 61675 ∧
    muC (47/100) = 51559 / 6167500 ∧
    muE (47/100) = 130406341 / 61675000000 := by
  norm_num [muB, muC, muE, ratio, a, b, c, e]

theorem coefficients_487 :
    ratio (487/1000) = 119667101 / 120883000 ∧
    muB (487/1000) = 475799 / 61675000 ∧
    muC (487/1000) = 14396207 / 12335000000 ∧
    muE (487/1000) = 361348043503 / 1233500000000000 := by
  norm_num [muB, muC, muE, ratio, a, b, c, e]

theorem cutoff_budget {t : ℝ} (v : Moments) (hanchor : -epsilon ≤ gap v (49/100))
    (hfail : gap v t ≤ 0) (h211 : 0 ≤ q211 v) (hr : 0 ≤ ratio t) (hB : 0 ≤ muB t) :
    muC t*q22 v + muE t*q4 v ≤ budget t := by
  have hid := anchor_identity v t (49/100) (by norm_num [a])
  change gap v t = ratio t * gap v (49/100) + muB t * q211 v +
    muC t * q22 v + muE t * q4 v at hid
  unfold budget
  linarith [mul_nonneg hB h211, mul_le_mul_of_nonneg_left hanchor hr]

/-- Weighted Cauchy–Schwarz in the two variables used for the cut seminorm. -/
private theorem split_squares (x y c₀ e₀ k : ℝ) (hc : 0 < c₀) (he : 0 < e₀)
    (hk : 0 < k) :
    (x+y)^2 ≤ (1/c₀+k/e₀)*(c₀*x^2+(e₀/k)*y^2) := by
  have hid : (1/c₀+k/e₀)*(c₀*x^2+(e₀/k)*y^2) - (x+y)^2 =
      (c₀*k*x-e₀*y)^2 / (c₀*e₀*k) := by
    field_simp
    ring
  linarith [div_nonneg (sq_nonneg (c₀*k*x-e₀*y)) (by positivity : 0 ≤ c₀*e₀*k)]

/-- If h = 1 - √(1-d), then the cut seminorm error 2h+h²/2 is at most 1.001d. -/
theorem projection_error (d : ℝ) (hd : 0 ≤ d) (hsmall : d ≤ 1 / 1000) :
    2*(1-Real.sqrt (1-d)) + (1-Real.sqrt (1-d))^2/2 ≤ kappa*d := by
  let h := 1-Real.sqrt (1-d)
  have hre : (Real.sqrt (1-d))^2 = 1-d := Real.sq_sqrt (by linarith)
  have h0 : 0 ≤ h := by
    dsimp [h]
    nlinarith [Real.sqrt_nonneg (1-d)]
  have h1 : h ≤ 1 := by dsimp [h]; linarith [Real.sqrt_nonneg (1-d)]
  have hid : h*(2-h)=d := by dsimp [h]; nlinarith
  have hle : h ≤ d := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hmini : h ≤ 1/1000 := by linarith
  change 2*h+h^2/2 ≤ kappa*d
  unfold kappa
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hmini)]


/-- The two exact numerical bounds before rounding. -/
theorem exact_bounds_47 :
    budget (47/100) / muE (47/100) = 309987 / 33988886750 ∧
    budget (47/100) * (1/muC (47/100) + kappa/muE (47/100)) =
      328003754427 / 28681391357500000 := by
  obtain ⟨hr, _, hc, he⟩ := coefficients_47
  norm_num [budget, hr, hc, he, kappa, epsilon]

theorem exact_bounds_487 :
    budget (487/1000) / muE (487/1000) = 63396534 / 908935017025 ∧
    budget (487/1000) * (1/muC (487/1000) + kappa/muE (487/1000)) =
      117316676738275023 / 1343451401913801250000 := by
  obtain ⟨hr, _, hc, he⟩ := coefficients_487
  norm_num [budget, hr, hc, he, kappa, epsilon]

/-- Uniformly normalized moment and seminorm assumptions for an arbitrary cutoff. -/
structure CutoffInput (t : ℝ) (v : Moments) (projectorCut : ℝ) : Prop where
  normalized : v 0 = 1
  archive : 2 * (nu - residualCap) ≤ energy v (49/100)
  nonpositiveGap : gap v t ≤ 0
  threeBlocks : 0 ≤ q211 v
  twoBlocks : 0 ≤ q22 v
  traceDeficit : 0 ≤ q4 v
  seminorm : projectorCut ≤
    (Real.sqrt (q22 v) + Real.sqrt
      (2*(1-Real.sqrt (1-q4 v)) + (1-Real.sqrt (1-q4 v))^2/2))^2

private theorem cutoff_bounds {t projectorCut : ℝ} {v : Moments}
    (H : CutoffInput t v projectorCut) (hr : 0 ≤ ratio t) (hB : 0 ≤ muB t)
    (hc : 0 < muC t) (he : 0 < muE t) (hsmall : budget t / muE t ≤ 1/1000) :
    q4 v ≤ budget t / muE t ∧ projectorCut ≤ budget t * (1/muC t + kappa/muE t) := by
  have hanchor := archive_gap v H.normalized H.archive
  have hb := cutoff_budget v hanchor H.nonpositiveGap H.threeBlocks hr hB
  have hd : q4 v ≤ budget t / muE t := by
    apply (le_div_iff₀ he).2
    linarith [mul_nonneg hc.le H.twoBlocks]
  have hk : 0 < kappa := by norm_num [kappa]
  have htr : projectorCut ≤ (Real.sqrt (q22 v) + Real.sqrt (kappa*q4 v))^2 := by
    apply H.seminorm.trans
    gcongr
    exact projection_error (q4 v) H.traceDeficit (hd.trans hsmall)
  have hs := split_squares (Real.sqrt (q22 v)) (Real.sqrt (kappa*q4 v))
    (muC t) (muE t) kappa hc he hk
  rw [Real.sq_sqrt H.twoBlocks, Real.sq_sqrt (mul_nonneg hk.le H.traceDeficit)] at hs
  have cancel : muE t/kappa*(kappa*q4 v)=muE t*q4 v := by field_simp
  rw [cancel] at hs
  refine ⟨hd, (htr.trans hs).trans ?_⟩
  rw [mul_comm (budget t)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Trace deficit and projected cut bound at t = 0.47. -/
theorem cutoff_47 {v : Moments} {projectorCut : ℝ} (H : CutoffInput (47/100) v projectorCut) :
    q4 v < 913 / 10^8 ∧ projectorCut < 1145 / 10^8 := by
  obtain ⟨hr, hb, hc, he⟩ := coefficients_47
  obtain ⟨hd, hp⟩ := exact_bounds_47
  obtain ⟨H₁, H₂⟩ := cutoff_bounds H (by norm_num [hr]) (by norm_num [hb])
    (by norm_num [hc]) (by norm_num [he]) (by norm_num [hd])
  exact ⟨H₁.trans_lt (by norm_num [hd]), H₂.trans_lt (by rw [hp]; norm_num)⟩

/-- The same two bounds at t = 0.487, in the same normalization. -/
theorem cutoff_487 {v : Moments} {projectorCut : ℝ} (H : CutoffInput (487/1000) v projectorCut) :
    q4 v < 698 / 10^7 ∧ projectorCut < 874 / 10^7 := by
  obtain ⟨hr, hb, hc, he⟩ := coefficients_487
  obtain ⟨hd, hp⟩ := exact_bounds_487
  obtain ⟨H₁, H₂⟩ := cutoff_bounds H (by norm_num [hr]) (by norm_num [hb])
    (by norm_num [hc]) (by norm_num [he]) (by norm_num [hd])
  exact ⟨H₁.trans_lt (by norm_num [hd]), H₂.trans_lt (by rw [hp]; norm_num)⟩

end WernerSharpCurve
