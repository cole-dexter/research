import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cole Dexter and GPT 6.2 Astra (Codex), November 30, 2026 (Pacific).
See the companion note in notes/planar-triangulation/toric-sections.md.
Run proofs/planar-triangulation/check.sh in the pinned Mathlib environment.

Arithmetic for counting the graded pieces of a hyperplane section, and
the transfer of cardinality estimates to planar triangulation counts. -/
namespace ToricArithmetic

/-- The counts left after the nonsingleton grades have been accounted for.
The error vanishes when the parameter is at most eight. -/
private theorem remainder {t x m : ℤ} (ht : 3 ≤ t) (hm : 0 ≤ m)
    (budget : 1 + (t-1)*m ≤ x) :
    0 ≤ 4*(x^2 - t*x + 2*t - 2*t*m) + t*max 0 (t-8) := by
  have err := mul_nonneg (show 0 ≤ t by omega) (le_max_left 0 (t-8))
  by_cases hx : t ≤ x
  · have hgap : 2*(m-1) ≤ x-t := by
      by_cases hlow : m ≤ 1
      · omega
      · nlinarith only [budget, mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ m-1 by omega)]
    have prod := mul_le_mul_of_nonneg_left hgap (show 0 ≤ t by omega)
    nlinarith only [prod, sq_nonneg (x-t), err]
  · have mz : m = 0 := by
      by_contra hn
      have q := mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ m-1 by omega)
      nlinarith only [q, budget, hx]
    rw [mz]
    have q := mul_le_mul_of_nonneg_left (le_max_right 0 (t-8)) (show 0 ≤ t by omega)
    nlinarith only [sq_nonneg (2*x-t), q]

/-- Uniform error form.  Division by four on both sides gives the error
$t\max(0,t-8)/4$ in the doubled cardinality inequality. -/
theorem filtration_integer_with_error {t h m n g : ℤ}
    (ht : 3 ≤ t) (hm : 0 ≤ m)
    (count : 2*n + t*h*(h+1) ≤ 2*h*g + 2*m)
    (budget : 1+(t-1)*m ≤ g-t*h) :
    8*t*n ≤ 4*(g^2 - t*g + 2*t) + t*max 0 (t-8) := by
  have remn := remainder ht hm budget
  have mult := mul_le_mul_of_nonneg_left count (show 0 ≤ 4*t by omega)
  nlinarith only [remn, mult]

/-- The exact filtration estimate in the parameter range three through eight. -/
theorem filtration_integer {t h m n g : ℤ}
    (ht : 3 ≤ t) (ht' : t ≤ 8) (hm : 0 ≤ m)
    (count : 2*n + t*h*(h+1) ≤ 2*h*g + 2*m)
    (budget : 1+(t-1)*m ≤ g-t*h) :
    2*t*n ≤ g^2 - t*g + 2*t := by
  have bd := filtration_integer_with_error ht hm count budget
  rw [max_eq_left (show t-8 ≤ 0 by omega), mul_zero, add_zero] at bd
  linarith only [bd]

/-- A subtraction-free natural-number interface for the finite grade counts. -/
theorem filtration_nat {t h m n g : ℕ}
    (ht : 3 ≤ t) (ht' : t ≤ 8)
    (count : 2*n + t*h*(h+1) ≤ 2*h*g + 2*m)
    (budget : 1 + t*m + t*h ≤ g + m) :
    2*t*n + t*g ≤ g^2 + 2*t := by
  have hei : (1:ℤ) + t*m + t*h ≤ g+m := by exact_mod_cast budget
  have hd := filtration_integer (t := (t:ℤ)) (h := (h:ℤ)) (m := (m:ℤ))
    (n := (n:ℤ)) (g := (g:ℤ)) (by exact_mod_cast ht) (by exact_mod_cast ht')
    (by positivity) (by exact_mod_cast count) (by nlinarith only [hei])
  exact_mod_cast (show 2*(t:ℤ)*n + t*g ≤ (g:ℤ)^2 + 2*t by linarith only [hd])

private theorem close_counts {n i a b t : ℝ}
    (hn : 2*t*n ≤ a^2 - t*a + 2*t) (hi : 2*t*i ≤ b^2 - t*b + 2*t)
    (hl : -t ≤ a-b) (hu : a-b ≤ t) :
    4*t*(n+i-2) ≤ (a+b-t)^2 := by
  have hg := mul_nonneg (show 0 ≤ t-(a-b) by linarith only [hu])
    (show 0 ≤ t+(a-b) by linarith only [hl])
  nlinarith only [hg, hn, hi]

/-- Transfer two full quadratic bounds to the squared triangulation inequality.
The parameter can be arbitrary nonnegative here. -/
theorem transfer_from_envelopes {t n i x y : ℝ}
    (ht : 0 ≤ t) (hx : t ≤ x) (hy : 0 ≤ y)
    (hin : i ≤ n) (hni : n ≤ i+y)
    (hn : 2*t*n ≤ x^2 - t*x + 2*t)
    (hi : 2*t*i ≤ y^2 - t*y + 2*t) :
    4*t*(n+i-2) ≤ (x+y-t)^2 := by
  by_cases hxy : x < y
  · have ic := (mul_le_mul_of_nonneg_left hin (show 0 ≤ 2*t by linarith only [ht])).trans hn
    have bd := close_counts hn ic (by linarith only [ht]) (by linarith only [ht])
    exact bd.trans (pow_le_pow_left₀ (by linarith only [ht, hx])
      (by linarith only [hxy] : x+x-t ≤ x+y-t) 2)
  · by_cases hgap : x ≤ y+t
    · exact close_counts hn hi (by linarith only [ht,hxy]) (by linarith only [hgap])
    · have mult := mul_le_mul_of_nonneg_left hni (show 0 ≤ 2*t by linarith only [ht])
      have capped : 2*t*n ≤ (y+t)^2 - t*(y+t) + 2*t := by nlinarith only [hi,mult]
      have bd := close_counts capped hi (by linarith only [ht]) (by linarith)
      exact bd.trans (pow_le_pow_left₀ (by linarith only [hy])
        (by linarith only [hgap] : (y+t)+y-t ≤ x+y-t) 2)

/-- The actual square-root inequality, including zero occupied interior.
Here $x$ is the total cardinality gain, $y$ the occupied interior gain,
and $n+i-2$ the triangulation count of the companion set. -/
theorem triangulation_sqrt {t n i x y : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 8) (hx : t ≤ x) (hy : 0 ≤ y)
    (hi0 : 0 ≤ i) (hin : i ≤ n) (hni : n ≤ i+y) (htau : 0 ≤ n+i-2)
    (hn : 2*t*n ≤ x^2 - t*x + 2*t)
    (hi : 0 < i → 2*t*i ≤ y^2 - t*y + 2*t) :
    Real.sqrt t + Real.sqrt (n+i-2) ≤ Real.sqrt (n+i-2+x+y) := by
  have hi' : 2*t*i ≤ y^2 - t*y + 2*t := by
    rcases eq_or_lt_of_le hi0 with hz | hp
    · rw [← hz]
      nlinarith only [sq_nonneg (2*y-t), mul_nonneg ht (show 0 ≤ 8-t by linarith only [ht'])]
    · exact hi hp
  have bd := transfer_from_envelopes ht hx hy hin hni hn hi'
  have L := Real.sq_sqrt ht
  have R := Real.sq_sqrt htau
  have sq : (2*Real.sqrt t*Real.sqrt (n+i-2))^2 = 4*t*(n+i-2) := by
    calc
      _ = 4*(Real.sqrt t)^2*(Real.sqrt (n+i-2))^2 := by ring
      _ = _ := by rw [L,R]
  have mix : 2*Real.sqrt t*Real.sqrt (n+i-2) ≤ x+y-t := by
    apply le_of_sq_le_sq _ (by linarith only [hx,hy])
    exact sq.le.trans bd
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mix,L,R]

#print axioms filtration_integer_with_error
#print axioms filtration_nat
#print axioms transfer_from_envelopes
#print axioms triangulation_sqrt
end ToricArithmetic
