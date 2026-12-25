import Mathlib

/-!
# A quantitative trace obstruction at the Pell endpoints of OEIS A260896

Cole Dexter (@cole-dexter) and GPT-6 via Codex.
These lemmas prove the real estimates and the final enumeration in the
gap argument. The reduction to a congruence in the quadratic ring and
the asymptotic estimate for the periods are in the accompanying note.
-/

namespace PellEndpoints

/-- With S = √m F and Z = u^(2r+1), the first conclusion bounds
the error after multiplying m − V by α². The second bounds D² times
the conjugate of V. The last bounds |β| / α. -/
theorem interval_estimates {S Z u : ℝ} (hz : 470 < Z)
    (hu : 2.414 < u) (hu' : u < 2.415)
    (hs : |S - Z/2| < 1.42) :
    |u * (S^2 - Z^2/4) / Z| < 3.5 ∧ S^2 / (4 * Z^2) < 1/15 ∧
    1.42 * Z / (u * S) < 1.2 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hs
  have hp : 0 < S := by linarith
  have hub : 0 < u := by linarith
  have hzp : 0 < Z := by linarith
  have hhi : S + Z/2 < 1.01 * Z := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hzp, div_lt_iff₀ hzp,
        show S^2 - Z^2/4 = (S - Z/2)*(S + Z/2) by ring,
        abs_mul, abs_of_pos hub, abs_mul, abs_of_pos (by linarith : 0 < S + Z/2)]
    calc
      _ < 2.415 * (1.42 * (1.01 * Z)) := by gcongr
      _ < _ := by linarith
  · rw [div_lt_iff₀ (by positivity : 0 < 4*Z^2)]
    have hsq : S^2 < (0.51*Z)^2 := by gcongr; linarith
    nlinarith
  · rw [div_lt_iff₀ (by positivity : 0 < u*S)]
    nlinarith [mul_lt_mul_of_pos_right hu hp]

/-- A trace separated from integers after scaling by the square of the norm
forces bounds on both embeddings. Here A = α², B = β²,
T = (u⁴ B + u⁻⁴ A)/4 and z is the candidate integer after the shift. -/
theorem trace_bounds {A B T : ℝ} {z : ℤ} (ha : 0 < A) (hb : 0 < B)
    (ht : 8*B ≤ T) (ht' : T ≤ 8.5*B + 0.0075*A)
    (hsep : 1/2 ≤ |(z : ℝ)*A*B - T|)
    (hnear : |(z : ℝ)*A*B - T| < 3.5*B + 1/15) :
    0.12 < B ∧ 0 < z ∧ A < 3.75^2 := by
  have hb' : 0.12 < B := by linarith
  obtain ⟨hl, hr⟩ := abs_lt.mp hnear
  have hpos : 0 < z := by
    by_contra! h
    have hh : (z : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hh ha.le) hb.le]
  refine ⟨hb', hpos, ?_⟩
  have h1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have h2 : A*B ≤ (z : ℝ)*A*B := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ A*B by positivity)]
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb'.le),
    mul_nonneg (sub_nonneg.mpr h) hb.le]

/-- Only four primitive starters survive the two embedding bounds. -/
theorem enumerate {a b : ℤ} {s : ℝ} (hs : 1.4 < s)
    (ha : 0 < (a : ℝ) + b*s) (ht : ((a : ℝ) + b*s)^2 < 3.75^2)
    (hb : |(a : ℝ) - b*s| < 1.2*((a : ℝ) + b*s))
    (hprim : IsCoprime a b) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨
      (a = 2 ∧ b = 1) := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hb
  have hmax : (a : ℝ) + b*s < 3.75 := by nlinarith
  have h1 : 0 ≤ a := by
    by_contra! h
    have : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    linarith
  have h2 : 0 ≤ b := by
    by_contra! h
    have hb1 : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    nlinarith
  by_cases ha0 : a = 0
  · subst a
    simp only [isCoprime_zero_left, Int.isUnit_iff] at hprim
    omega
  by_cases hb0 : b = 0
  · subst b
    simp only [isCoprime_zero_right, Int.isUnit_iff] at hprim
    omega
  have h3 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have h4 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h5 : (a : ℝ) < 3 := by nlinarith
  have h6 : (b : ℝ) < 2 := by nlinarith
  have h7 : a < 3 := by exact_mod_cast h5
  have h8 : b < 2 := by exact_mod_cast h6
  omega

end PellEndpoints

/-!
# A parity obstruction for primitive Pell coordinates

The trace numerator x² + 2y² is odd when x is odd. For even x, primitivity
requires y odd and the norm is even, so the numerator is 2 modulo 4
while every multiple of twice the squared norm is 0 modulo 4.
-/

namespace PellEndpoints

/-- A primitive pair cannot have integral trace after dividing by twice
the squared norm. Both signs of the norm are allowed. -/
theorem trace_ne {x y D : ℤ} (hc : IsCoprime x y)
    (hn : x^2 - 2*y^2 = D ∨ x^2 - 2*y^2 = -D) (z : ℤ) :
    x^2 + 2*y^2 ≠ 2*z*D^2 := by
  intro he
  have hx : Even (x^2) := by
    refine ⟨z*D^2 - y^2, ?_⟩
    linear_combination he
  obtain ⟨a, ha⟩ := (Int.even_pow.mp hx).1
  have hd : Even D := by
    rcases hn with hn | hn
    · refine ⟨2*a^2 - y^2, ?_⟩
      rw [← hn, ha]
      ring
    · refine ⟨y^2 - 2*a^2, ?_⟩
      rw [ha] at hn
      linear_combination hn
  obtain ⟨b, hb⟩ := hd
  have hy : Even (y^2) := by
    refine ⟨2*z*b^2 - a^2, ?_⟩
    rw [ha, hb] at he
    linarith only [he]
  obtain ⟨c, hc'⟩ := (Int.even_pow.mp hy).1
  obtain ⟨u,v,huv⟩ := hc
  have h1 : Even (1 : ℤ) := by
    refine ⟨u*a + v*c, ?_⟩
    rw [← huv, ha, hc']
    ring
  norm_num at h1

/-- A uniform half-unit lower bound, with all arithmetic in the absolute
value interpreted over the reals. -/
theorem trace_separation {x y D : ℤ} (hc : IsCoprime x y)
    (hn : x^2 - 2*y^2 = D ∨ x^2 - 2*y^2 = -D) (z : ℤ) :
    (1 : ℝ)/2 ≤ |(z : ℝ)*(D : ℝ)^2 - ((x : ℝ)^2 + 2*(y : ℝ)^2)/2| := by
  have hi := Int.one_le_abs (sub_ne_zero.mpr (trace_ne hc hn z).symm)
  have hr : (1 : ℝ) ≤ |2*(z : ℝ)*(D : ℝ)^2 - ((x : ℝ)^2 + 2*(y : ℝ)^2)| := by
    exact_mod_cast hi
  rw [show (2 : ℝ)*(z : ℝ)*(D : ℝ)^2 - ((x : ℝ)^2 + 2*(y : ℝ)^2) =
      2 * ((z : ℝ)*(D : ℝ)^2 - ((x : ℝ)^2 + 2*(y : ℝ)^2)/2) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hr
  linarith only [hr]

end PellEndpoints

/-!
# Open endpoints for the two Pell starters in A260896

Both square tests are cleared of denominators. For each sign, the stronger
lower and upper tests would put an integer strictly between two consecutive
integers. The proof also covers zero coordinates without division.
-/

namespace PellEndpoints

/-- Both strict square tests in the order H, K, with 2 cleared in the latter. -/
def Witness (n k h m : ℤ) : Prop :=
  n^2 < m*h^2 ∧ m*h^2 < (n+1)^2 ∧
  2*n^2 < m*k^2 ∧ m*k^2 < 2*(n+1)^2

/-- Two strict bounds with possibly different nonnegative multipliers. -/
private lemma no_gap {l m a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : l*a < m*a) (hi : m*b < (l+1)*b) : False := by
  by_cases hm : m ≤ l
  · exact lo.not_ge (mul_le_mul_of_nonneg_right hm ha)
  · exact hi.not_ge (mul_le_mul_of_nonneg_right (by omega : l+1 ≤ m) hb)

/-- For norm +1 the consecutive integer endpoints are (2h+k)² and (2h+k)²+1.
The implicit sign in the cross term is absorbed into the signed integer k. -/
theorem norm_one (k h : ℤ) (hp : k^2 = 2*h^2+1) :
    ¬ ∃ m : ℤ, Witness (2*h^2+k*h) k h m := by
  have lo : (2*h^2+k*h)^2 = (2*h+k)^2*h^2 := by ring
  have hi : 2*(2*h^2+k*h+1)^2 = ((2*h+k)^2+1)*k^2 := by
    rw [show 2*h^2+k*h+1 = k^2+k*h by linarith]
    linear_combination k^2 * hp
  rintro ⟨m, hl, _, _, hu⟩
  rw [lo] at hl
  rw [hi] at hu
  exact no_gap (sq_nonneg h) (sq_nonneg k) hl hu

/-- For norm -1 the consecutive integer endpoints are 2(k+h)² and 2(k+h)²+1. -/
theorem norm_neg_one (k h : ℤ) (hp : k^2 = 2*h^2-1) :
    ¬ ∃ m : ℤ, Witness (k^2+k*h) k h m := by
  have lo : 2*(k^2+k*h)^2 = 2*(k+h)^2*k^2 := by ring
  have hi : (k^2+k*h+1)^2 = (2*(k+h)^2+1)*h^2 := by
    rw [show k^2+k*h+1 = 2*h^2+k*h by linarith]
    linear_combination -h^2 * hp
  rintro ⟨m, _, hu, hl, _⟩
  rw [lo] at hl
  rw [hi] at hu
  exact no_gap (sq_nonneg k) (sq_nonneg h) hl hu

/-- The two choices of index at norm +1. -/
theorem norm_one_both (n k h : ℤ) (hp : k^2 = 2*h^2+1)
    (hn : n = 2*h^2+k*h ∨ n = 2*h^2-k*h) :
    ¬ ∃ m : ℤ, Witness n k h m := by
  rcases hn with rfl | rfl
  · exact norm_one k h hp
  · simpa only [Witness, neg_sq, neg_mul, ← sub_eq_add_neg] using
      norm_one (-k) h (by rw [neg_sq, hp])

/-- The two choices of index at norm -1. -/
theorem norm_neg_one_both (n k h : ℤ) (hp : k^2 = 2*h^2-1)
    (hn : n = k^2+k*h ∨ n = k^2-k*h) :
    ¬ ∃ m : ℤ, Witness n k h m := by
  rcases hn with rfl | rfl
  · exact norm_neg_one k h hp
  · simpa only [Witness, neg_sq, neg_mul, ← sub_eq_add_neg] using
      norm_neg_one (-k) h (by rw [neg_sq, hp])

/-- Multiplication of k+h√2 by √2 exchanges the tests and doubles m. -/
theorem sqrt_two {n k h m : ℤ} (hw : Witness n (2*h) k m) :
    Witness n k h (2*m) := by
  obtain ⟨a,b,c,d⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [c]
  · linarith only [d]
  · linarith only [a]
  · linarith only [b]

/-- Common integer factors of k,h can be absorbed into m. -/
theorem scale {n k h m d : ℤ} (hw : Witness n (d*k) (d*h) m) :
    Witness n k h (m*d^2) := by
  simpa only [Witness, mul_pow, mul_assoc] using hw

end PellEndpoints
