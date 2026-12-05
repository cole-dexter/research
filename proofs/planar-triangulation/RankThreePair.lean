import Mathlib.Tactic

/-! Real arithmetic separating the large-ratio Gardner--Gronchi estimates from
the planar sumset and occupied-interior arguments. -/
namespace PlanarTriangulation.RankThreePair

/-- The endpoint bound for the full interval of interior densities. -/
theorem density_interval {u v V : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (lo : u/2 ≤ v) (hi : v ≤ u) (sq : 4*V^2 ≤ 9*(u^2+v^2)) :
    2*V ≤ (59/25)*u+2*v := by
  have h1 := mul_nonneg (show 0 ≤ v-u/2 by linarith) (show 0 ≤ u-v by linarith)
  have h2 := mul_nonneg hu (show 0 ≤ v-u/2 by linarith)
  have hsq : (2*V)^2 ≤ ((59/25)*u+2*v)^2 := by
    nlinarith only [sq, h1, h2, sq_nonneg u]
  by_contra! bad
  have hpos := mul_pos (show 0 < 2*V-((59/25)*u+2*v) by linarith)
    (show 0 < 2*V+((59/25)*u+2*v) by linarith)
  nlinarith only [hsq, hpos]

private theorem shorten {n i M : ℝ} (hM : 4 ≤ M) (hi : 0 ≤ i) (hin : i ≤ n)
    (hn : 4*M ≤ n) (h5 : n ≤ 5*M) :
    2*Real.sqrt ((n+i-2)*(2*M+1)) ≤ 2*Real.sqrt ((n+i)*(2*M+1))-8/9 := by
  let T := Real.sqrt ((n+i-2)*(2*M+1))
  let V := Real.sqrt ((n+i)*(2*M+1))
  have h2 : 0 ≤ 2*M+1 := by linarith
  have ht : T^2 = (n+i-2)*(2*M+1) :=
    Real.sq_sqrt (mul_nonneg (by linarith) h2)
  have hv : V^2 = (n+i)*(2*M+1) :=
    Real.sq_sqrt (mul_nonneg (by linarith) h2)
  have ht0 : 0 ≤ T := Real.sqrt_nonneg _
  have hv0 : 0 ≤ V := Real.sqrt_nonneg _
  have htV : T ≤ V := by
    dsimp [T,V]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) h2)
  have lim : V ≤ (9/4)*(2*M+1) := by
    have wg := mul_nonneg h2 (show 0 ≤ (81/16)*(2*M+1)-(n+i) by linarith)
    by_contra! bad
    have hp := mul_pos (show 0 < V-(9/4)*(2*M+1) by linarith)
      (show 0 < V+(9/4)*(2*M+1) by linarith)
    nlinarith only [hv, wg, hp]
  change 2*T ≤ 2*V-8/9
  by_contra! bad
  have hpos := mul_pos (show 0 < 4/9-(V-T) by linarith) (show 0 < (9/2)*(2*M+1) by linarith)
  have hnn := mul_nonneg (show 0 ≤ V-T by linarith) (show 0 ≤ (9/2)*(2*M+1)-(V+T) by linarith)
  nlinarith only [ht,hv,hpos,hnn]

/-- Large-density branch, in the exact unscaled units of the cardinality proof. -/
theorem dense_companion {n i M L : ℝ} (hM : 4 ≤ M) (hi : n/4 ≤ i) (hin : i ≤ n)
    (hn : 4*M ≤ n) (h4 : 19/8 ≤ L) (h5 : 5*M ≤ n → 99/40 ≤ L) :
    1+2*Real.sqrt ((n+i-2)*(2*M+1)) ≤ L*Real.sqrt (n*M)+2*Real.sqrt (i*M) := by
  let u := Real.sqrt (n*M)
  let v := Real.sqrt (i*M)
  let V := Real.sqrt ((n+i)*(2*M+1))
  have hM0 : 0 ≤ M := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hi0 : 0 ≤ i := by linarith
  have hu : u^2 = n*M := Real.sq_sqrt (mul_nonneg hn0 hM0)
  have hv : v^2 = i*M := Real.sq_sqrt (mul_nonneg hi0 hM0)
  have hV : V^2 = (n+i)*(2*M+1) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have huv : u/2 ≤ v := by
    by_contra! less
    have hpos := mul_pos (show 0 < u/2-v by linarith) (show 0 < u/2+v by linarith)
    nlinarith only [hpos, hu, hv, mul_le_mul_of_nonneg_right hi hM0]
  have hvu : v ≤ u := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hin hM0)
  have comp : 4*V^2 ≤ 9*(u^2+v^2) := by
    nlinarith only [hV, hu, hv, mul_nonneg (show 0 ≤ n+i by linarith) (show 0 ≤ M-4 by linarith)]
  have dens := density_interval hu0 hv0 huv hvu comp
  change 1+2*Real.sqrt ((n+i-2)*(2*M+1)) ≤ L*u+2*v
  by_cases more : 5*M ≤ n
  · have hgap : 80/9 ≤ u := by
      by_contra! bad
      have hpos := mul_pos (show 0 < 80/9-u by linarith) (show 0 < 80/9+u by linarith)
      nlinarith only [hu, hpos, mul_le_mul_of_nonneg_right more hM0,
        mul_nonneg (show 0 ≤ M-4 by linarith) (show 0 ≤ M+4 by linarith)]
    have hshort : Real.sqrt ((n+i-2)*(2*M+1)) ≤ V :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    nlinarith only [dens, hshort, hgap, mul_le_mul_of_nonneg_right (h5 more) hu0]
  · have hgap : 8 ≤ u := by
      by_contra! bad
      have hpos := mul_pos (show 0 < 8-u by linarith) (show 0 < 8+u by linarith)
      nlinarith only [hu, hpos, mul_le_mul_of_nonneg_right hn hM0,
        mul_nonneg (show 0 ≤ M-4 by linarith) (show 0 ≤ M+4 by linarith)]
    have hshort := shorten hM hi0 hin hn (by linarith)
    change 2*Real.sqrt ((n+i-2)*(2*M+1)) ≤ 2*V-8/9 at hshort
    nlinarith only [dens, hshort, hgap, mul_le_mul_of_nonneg_right h4 hu0]

/-- The ordered interior translate alone suffices when i/n≤1/4.
Only the smaller full-dimensional summand enters analytically. -/
theorem sparse_companion {n i M L : ℝ} (hM : 4 ≤ M) (hi : i ≤ n/4)
    (hi0 : 0 ≤ i) (hn : 4*M ≤ n) (hL : 19/8 ≤ L) :
    2*Real.sqrt ((n+i-2)*(2*M+1)) ≤ n-i+L*Real.sqrt (n*M)-2 := by
  let u := Real.sqrt (n*M)
  let T := Real.sqrt ((n+i-2)*(2*M+1))
  have hM0 : 0 ≤ M := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hu : u^2 = n*M := Real.sq_sqrt (mul_nonneg hn0 hM0)
  have ht : T^2 = (n+i-2)*(2*M+1) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have T0 : 0 ≤ T := Real.sqrt_nonneg _
  have n2 : 2*u ≤ n := by
    by_contra! bad
    have hpos := mul_pos (show 0 < 2*u-n by linarith) (show 0 < 2*u+n by linarith)
    nlinarith only [hu, hpos, mul_le_mul_of_nonneg_left hn hn0]
  have u8 : 8 ≤ u := by
    by_contra! bad
    have hpos := mul_pos (show 0 < 8-u by linarith) (show 0 < 8+u by linarith)
    nlinarith only [hpos, hu, mul_le_mul_of_nonneg_right hn hM0,
      mul_nonneg (show 0 ≤ M-4 by linarith) (show 0 ≤ M+4 by linarith)]
  have h1 := mul_nonneg (show 0 ≤ 5*n/4-(n+i-2) by linarith) (show 0 ≤ 2*M+1 by linarith)
  have h2 := mul_nonneg hn0 (show 0 ≤ 9*M/4-(2*M+1) by linarith)
  have hbound : 2*T ≤ (29/8)*u := by
    by_contra! bad
    have hpos := mul_pos (show 0 < 2*T-(29/8)*u by linarith) (show 0 < 2*T+(29/8)*u by linarith)
    nlinarith only [h1,h2,hpos,ht,hu,sq_nonneg u]
  change 2*T ≤ n-i+L*u-2
  nlinarith only [hi,n2,u8,hbound,mul_le_mul_of_nonneg_right hL u0]

/-- Algebraic monotonicity certificate after the substitution x = r^(1/6). -/
theorem slope_mono {c x y : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) (hx : 1 ≤ x)
    (hxy : x ≤ y) :
    3*c*x+3*c^2/x-5/(6*x^3) ≤ 3*c*y+3*c^2/y-5/(6*y^3) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have xy : c ≤ x*y := by
    nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) yp.le, hxy, hx, hc]
  have nonneg := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr xy)
  have sr : x+c/x ≤ y+c/y := by
    rw [← mul_le_mul_iff_of_pos_right (mul_pos xp yp)]
    calc
      (x+c/x)*(x*y) = x*x*y+c*y := by field_simp
      _ ≤ y*x*y+c*x := by nlinarith only [nonneg]
      _ = (y+c/y)*(x*y) := by field_simp
  have frac : 5/(6*y^3) ≤ 5/(6*x^3) := by gcongr
  have sc := mul_le_mul_of_nonneg_left sr (show 0 ≤ 3*c by linarith)
  calc
    3*c*x+3*c^2/x-5/(6*x^3) = 3*c*(x+c/x)-5/(6*x^3) := by ring
    _ ≤ 3*c*(y+c/y)-5/(6*y^3) := by linarith only [sc, frac]
    _ = _ := by ring

#print axioms density_interval
#print axioms sparse_companion
#print axioms slope_mono
#print axioms dense_companion
end PlanarTriangulation.RankThreePair
