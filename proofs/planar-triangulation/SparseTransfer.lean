import Mathlib.Tactic

/-! Interior-site transfer for the private sparse-interior planar theorem. The section
and geometric translate inequalities are inputs. All cardinalities can be cast to ℝ. -/
namespace PlanarTriangulation.Sparse

private def env (t z : ℝ) : ℝ := 2 * t + z * (z - t)

/-- Terminal budget on the uncapped cost branch, including surplus budget. -/
theorem single_uncapped {t p u g : ℝ} (ht : 0 ≤ t) (hg : t-p-2+2*u ≤ g) :
    2*t*u ≤ 2*t+g*(g-t)+t*p-(g-t)^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left hg ht]

/-- The capped terminal budget carries no envelope deficiency. -/
theorem single_capped {t u g : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hg : 3*t/2+u ≤ g) :
    2*t*u ≤ 2*t+g*(g-t) := by
  have h := mul_nonneg (show 0 ≤ g-(3*t/2+u) by linarith)
    (show 0 ≤ g+(3*t/2+u)-t by linarith)
  nlinarith only [h, ht, sq_nonneg t, sq_nonneg u]

/-- A further positive layer absorbs the entire error left by its tail. -/
theorem prefix_gain {t p u v c : ℝ} (hp : 2 ≤ p) (ht : 81*p ≤ t) (hu : 1 ≤ u)
    (hs : t-p ≤ v) (hv : u ≤ v) (hc : min (3*t/2) (t-p-2+u) ≤ c) :
    2*t*u+t*p ≤ (v+c)*(v+c-t)-v*(v-t) := by
  have ht0 : 0 ≤ t := by linarith
  by_cases large : 2*p+2 ≤ u
  · have hl : t+p ≤ c := le_trans (le_min (by linarith) (by linarith)) hc
    have h := mul_nonneg (show 0 ≤ c-t-p by linarith)
      (show 0 ≤ 2*v+c+p by linarith)
    have hpv := mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ v by linarith)
    nlinarith only [h, hpv, sq_nonneg p, mul_le_mul_of_nonneg_left hv ht0]
  · have hl : 3*t/4 ≤ c := le_trans (le_min (by linarith) (by linarith)) hc
    have h1 := mul_nonneg (show 0 ≤ c-3*t/4 by linarith)
      (show 0 ≤ 2*v+c-t by linarith)
    have h2 := mul_nonneg ht0 (show 0 ≤ 2*v+c-t-5*t/4 by linarith)
    have h3 := mul_nonneg ht0 (show 0 ≤ 15*t/16-2*u-p by linarith)
    nlinarith only [h1,h2,h3]

/-- Normalized upper end of the single-layer loss window. -/
theorem window_upper {t p g : ℝ} (hp : 0 < p) (ht : 81*p ≤ t)
    (h : (g-t)^2 ≤ t*p) : 9*g ≤ 10*t := by
  by_contra! greater
  have h1 := mul_pos (show 0 < 9*g-10*t by linarith) (show 0 < 9*g-8*t by linarith)
  have h2 := mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t-81*p by linarith)
  nlinarith only [h1,h2,h]

private theorem combine {n i t X Y : ℝ}
    (h : 2*t*(n+i) ≤ env t X + env t Y + (t^2-(X-Y)^2)/2) :
    4*t*(n+i-2) ≤ (X+Y-t)^2 := by
  unfold env at h
  nlinarith only [h]

/-- Both possible deficiencies are at most p/2. A strict deficiency requires its
budget to be at most 10t/9. The interior translates supply the third estimate. -/
theorem sparse_transfer {n i t p x y : ℝ}
    (hp : 0 < p) (ht : 81*p ≤ t) (hi : i ≤ n)
    (hx : t-p ≤ x) (hy : t-p ≤ y)
    (hn : 2*t*n ≤ 2*t+x*(x-t)+t*p)
    (hj : 2*t*i ≤ 2*t+y*(y-t)+t*p)
    (hxn : 2*t+x*(x-t) < 2*t*n → 9*x ≤ 10*t)
    (hyj : 2*t+y*(y-t) < 2*t*i → 9*y ≤ 10*t)
    (hm : n ≤ i+y-3*p) :
    4*t*(n+i-2) ≤ (x+y-t)^2 := by
  have ht0 : 0 ≤ t := by linarith
  have ht81 := mul_nonneg ht0 (show 0 ≤ t-81*p by linarith)
  have htp := mul_nonneg ht0 hp.le
  by_cases first : y ≤ x
  · by_cases large : y+t ≤ x
    · have hk : 4*t*(n+i-2) ≤ (y+t+y-t)^2 := by
        apply combine
        unfold env
        nlinarith only [hj, mul_le_mul_of_nonneg_left hm ht0, htp]
      nlinarith only [hk, mul_nonneg (show 0 ≤ x-y-t by linarith) (show 0 ≤ x+3*y-t by linarith)]
    · have hd : 0 ≤ t^2-(x-y)^2 :=
        by nlinarith only [mul_nonneg (show 0 ≤ t-(x-y) by linarith) (show 0 ≤ t+(x-y) by linarith)]
      apply combine
      unfold env
      by_cases exactn : 2*t*n ≤ 2*t+x*(x-t)
      · by_cases exacti : 2*t*i ≤ 2*t+y*(y-t)
        · nlinarith only [exactn, exacti, hd]
        · have yw := hyj (lt_of_not_ge exacti)
          by_cases gap : 9*p/8 ≤ t-(x-y)
          · have hgap := mul_nonneg (show 0 ≤ (t-(x-y))-9*p/8 by linarith) (show 0 ≤ 2*t-(t-(x-y))-9*p/8 by linarith)
            have hp16 := mul_nonneg hp.le (show 0 ≤ 16*t-81*p by linarith)
            nlinarith only [exactn, hj, hgap, hp16]
          · have h1 := mul_nonneg (show 0 ≤ 9*p/8-(t-(x-y)) by linarith) (show 0 ≤ 29*t/9 by linarith)
            have h2 := mul_nonneg (show 0 ≤ t-(x-y) by linarith) (show 0 ≤ 29*t/9-(2*y+t-(t-(x-y))) by linarith)
            nlinarith only [mul_le_mul_of_nonneg_left hm ht0, hj, hd, h1, h2, htp]
      · have xw := hxn (lt_of_not_ge exactn)
        have hq := mul_nonneg (show 0 ≤ t/4-(x-y) by linarith) (show 0 ≤ t/4+(x-y) by linarith)
        nlinarith only [hn, hj, hq, ht81, htp]
  · have hk : 4*t*(n+i-2) ≤ (x+x-t)^2 := by
      apply combine
      unfold env
      nlinarith only [mul_le_mul_of_nonneg_left hi ht0, hn, ht81, htp]
    nlinarith only [hk, mul_nonneg (show 0 ≤ y-x by linarith) (show 0 ≤ 3*x+y-2*t by linarith)]

#print axioms single_uncapped
#print axioms single_capped
#print axioms prefix_gain
#print axioms window_upper
#print axioms sparse_transfer
end PlanarTriangulation.Sparse
