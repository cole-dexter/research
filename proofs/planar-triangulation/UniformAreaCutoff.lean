import Mathlib.Tactic

/-! Scalar transfer for a degree surplus in a charged Laurent filtration.
The constructors retain the original envelope on every positive suffix. -/
namespace PlanarTriangulation.UniformCutoff

noncomputable def F (t g : ℝ) := 1 + g * (g - t) / (2*t)

private theorem change_degree {t d g : ℝ} (ht : 0 < t) (hd : d=t+1) :
    F t g - F d g = g^2/(2*t*d) := by
  have hd0 : 0 < d := by linarith
  unfold F
  field_simp
  rw [hd]
  ring

private theorem small_budget {t d g : ℝ} (ht : 0 < t) (hd : d=t+1)
    (hg : 0 ≤ g) (hsmall : g ≤ 2*d) : F t g ≤ F d g + 2*d/t := by
  have hd0 : 0 < d := by linarith
  have hsq : g^2 ≤ 4*d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (show 0≤2*d+g by linarith)]
  have heq := change_degree (g:=g) ht hd
  have hnum : g^2/(2*t*d) ≤ 2*d/t := by
    apply (div_le_div_iff₀ (by positivity) ht).2
    nlinarith [mul_le_mul_of_nonneg_right hsq ht.le]
  linarith

/-- On the high-budget part a charge either dominates its mass or is at least
the improved degree. The latter branch relies on the future reserve. -/
theorem gain_pays_mass {d s c u : ℝ} (hd : 0<d) (hs : 0≤s) (hc : 0≤c)
    (hu : u≤s) (dichotomy : u≤c ∨ d≤c) (hg : 2*d≤s+c) :
    F d s + u ≤ F d (s+c) := by
  have heq : (F d (s+c) - F d s) * (2*d) = c*(2*s+c-d) := by
    unfold F
    field_simp
    ring
  by_cases h : d≤c
  · have hpos := mul_nonneg (sub_nonneg.mpr h) (show 0≤2*s+c by linarith)
    have hh : s*(2*d) ≤ (F d (s+c) - F d s)*(2*d) := by nlinarith
    have := (le_of_mul_le_mul_right hh (show 0<2*d by linarith))
    linarith
  · have huo := dichotomy.resolve_right h
    have hpos := mul_nonneg hc (show 0≤2*s+c-3*d by linarith)
    have hh : c*(2*d) ≤ (F d (s+c) - F d s)*(2*d) := by nlinarith
    have := (le_of_mul_le_mul_right hh (show 0<2*d by linarith))
    linarith

theorem terminal_pays_mass {d g c u : ℝ} (hd : 0<d) (hg : 2*d≤g)
    (hu : u+c≤g) (dichotomy : u≤c ∨ d≤c) : u ≤ F d g := by
  have hub : u ≤ g-d := by rcases dichotomy with h | h <;> linarith
  have heq : (F d g - (g-d))*(2*d) = 2*d+(g-d)*(g-2*d) := by
    unfold F
    field_simp
    ring
  have hp := mul_nonneg (show 0≤g-d by linarith) (sub_nonneg.mpr hg)
  have hpos : 0 ≤ (F d g - (g-d))*(2*d) := by linarith
  have := nonneg_of_mul_nonneg_left hpos (show 0<2*d by linarith)
  linarith

/-- Actual Laurent histories supply the original sharp bound on each suffix,
the reserve for each positive mass, and the secondary degree dichotomy. -/
inductive History (t d p : ℝ) : ℝ → ℝ → Prop
| leaf (g u c : ℝ) (g0 : 0≤g) (reserve : u+c≤g) (cost : u≤c ∨ d≤c)
    (old : u≤F t g+p/2) : History t d p g u
| step {s q : ℝ} (tail : History t d p s q) (c u : ℝ) (s0 : 0≤s) (c0 : 0≤c)
    (reserve : u≤s) (cost : u≤c ∨ d≤c) (old : q+u≤F t (s+c)+p/2) :
    History t d p (s+c) (q+u)

theorem refined_envelope {t d p g n : ℝ} (ht : 0<t) (hd : d=t+1)
    (hp : 0≤p) (hist : History t d p g n) : n≤F d g+p/2+2*d/t := by
  have hd0 : 0<d := by linarith
  have hpen : 0<2*d/t := by positivity
  induction hist with
  | leaf g u c g0 reserve cost old =>
    by_cases h : g≤2*d
    · linarith [small_budget ht hd g0 h]
    · linarith [terminal_pays_mass hd0 (le_of_not_ge h) reserve cost]
  | step tail c u s0 c0 reserve cost old ih =>
    rename_i s q
    by_cases h : s+c≤2*d
    · linarith [small_budget ht hd (add_nonneg s0 c0) h]
    · linarith [gain_pays_mass hd0 s0 c0 reserve cost (le_of_not_ge h)]

theorem exact_envelope_above {t d p g n : ℝ} (ht : 0<t) (hd : d=t+1)
    (hp : 0≤p) (hist : History t d p g n) (high : 4*d^2+t*d*p≤g^2) :
    n≤F t g := by
  have hd0 : 0<d := by linarith
  have h1 := refined_envelope ht hd hp hist
  have h2 := change_degree (g:=g) ht hd
  have h3 : p/2+2*d/t ≤ g^2/(2*t*d) := by
    apply (le_div_iff₀ (by positivity)).2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right high ht.le]
  linarith

/-- The two possible positive secondary residues below the improved degree
cannot have total mass exceeding their integer charge. -/
theorem small_curve_mass {h c u : ℕ} (hh : 1≤h) (hc : c≤2*h+1)
    (mass : u≤(c-h)+(c-2*h)) : u≤c := by omega

private theorem bounded_numerator {t d p y n : ℝ} (ht : 5≤t) (hd : d=t+1)
    (high : y^2 < 4*d^2+t*d*p) (hn : n≤F t (y+t)-p/2) :
    8*t*n < 8*t+16*d^2+4*t*d*p+8*t*d+t^2*p-4*t*p := by
  have ht0 : 0<t := by linarith
  have hd0 : 0<d := by linarith
  have htangent0 : (4*y)*d ≤ (8*d+t*p)*d := by nlinarith [sq_nonneg (y-2*d)]
  have htangent : 4*y≤8*d+t*p := le_of_mul_le_mul_right htangent0 hd0
  have hfrac : n+p/2-1 ≤ (y+t)*((y+t)-t)/(2*t) := by unfold F at hn; linarith
  have hmul := (le_div_iff₀ (show 0<2*t by linarith)).mp hfrac
  nlinarith [mul_le_mul_of_nonneg_left htangent ht0.le]

/-- A failure below the cutoff for the interior growth budget has bounded
full companion cardinality. The geometric input is the interior-translate estimate. -/
theorem failure_size {t d p y n : ℝ} (ht : 5≤t) (hd : d=t+1) (hp : 1≤p)
    (high : y^2 < 4*d^2+t*d*p) (hn : n≤F t (y+t)-p/2) :
    n<d*(p+4) := by
  have hN := bounded_numerator ht hd high hn
  have ht0 : 0<t := by linarith
  have hpos : 0≤t*(3*t+8) := by positivity
  have hpbound := mul_le_mul_of_nonneg_left hp hpos
  rw [hd] at hN ⊢
  apply lt_of_mul_lt_mul_left (a:=8*t)
  · nlinarith [sq_nonneg (t-3), mul_nonneg (show 0≤t-5 by linarith) (show 0≤t+1 by linarith)]
  · positivity

theorem failure_size_strong {t d p y n : ℝ} (ht : 5≤t) (hd : d=t+1) (hp : 2≤p)
    (high : y^2 < 4*d^2+t*d*p) (hn : n≤F t (y+t)-p/2) :
    n<d*(p+3) := by
  have hN := bounded_numerator ht hd high hn
  have ht0 : 0<t := by linarith
  have hpos : 0≤t*(3*t+8) := by positivity
  have hpbound := mul_le_mul_of_nonneg_left hp hpos
  rw [hd] at hN ⊢
  apply lt_of_mul_lt_mul_left (a:=8*t)
  · nlinarith [sq_nonneg (t-3), mul_nonneg (show 0≤t-5 by linarith) (show 0≤t+1 by linarith)]
  · positivity

/-- Two supplied filtration histories and the interior-translate inequality
rule out all larger companion sizes, with no additional numeric hypotheses
on their numbers of layers or on the excess of the first growth over the second. -/
theorem failure_companion_cutoff {t d p x y n i : ℝ} (ht : 5≤t)
    (hd : d=t+1) (hp : 2≤p) (hy : 0≤y) (hxy : y≤x)
    (outer : History t d p x n) (lowerHist : History t d p y i)
    (htranslate : n ≤ i + y - p)
    (bad : (x+y-t)^2 < 4*t*(n+i-2)) : n<d*(p+3) := by
  have ht0 : 0<t := by linarith
  have hp0 : 0≤p := by linarith
  have hOld : i ≤ F t y+p/2 := by cases lowerHist <;> assumption
  have hshift : F t (y+t)=F t y+y := by unfold F; field_simp; ring
  apply failure_size_strong (y:=y) ht hd hp _ (by linarith)
  by_contra! hhigh
  have houter := exact_envelope_above ht0 hd hp0 outer (le_trans hhigh (sq_le_sq' (by linarith) hxy))
  have hinner := exact_envelope_above ht0 hd hp0 lowerHist hhigh
  have hprod := mul_le_mul_of_nonneg_left (add_le_add houter hinner) (show 0 ≤ 4*t by linarith)
  have hsum : 4*t*(F t x+F t y-2) = (x+y-t)^2+(x-y)^2-t^2 := by
    unfold F; field_simp; ring
  by_cases hdiff : x-y≤t
  · nlinarith [mul_nonneg (show 0≤t-(x-y) by linarith) (show 0≤t+x-y by linarith)]
  · have hmass : n+i≤2*F t y+y := by linarith
    have hInt : 4*t*(2*F t y+y-2)=4*y^2 := by unfold F; field_simp; ring
    have hmin := mul_le_mul_of_nonneg_left hmass (show 0≤4*t by linarith)
    nlinarith [mul_nonneg (show 0≤(x+y-t)-2*y by linarith) (show 0≤(x+y-t)+2*y by linarith)]

#print axioms failure_companion_cutoff
#print axioms small_curve_mass
#print axioms refined_envelope
#print axioms exact_envelope_above
#print axioms failure_size
#print axioms failure_size_strong

end PlanarTriangulation.UniformCutoff
