import Mathlib.Tactic

/-! The arithmetic transfer for a three-height summand. The geometric and
Laurent-series hypotheses supplying the inputs are established in the note. -/
namespace PlanarTriangulation.FourCompanionRows

noncomputable def F (t g : ℝ) := 1 + g * (g - t) / (2*t)

private theorem increment {t s c : ℝ} (ht : 0 < t) :
    (F t (s+c) - F t s) * (2*t) = c*(2*s+c-t) := by
  unfold F
  field_simp
  ring

theorem first_layer {t p s c u tail : ℝ} (ht : 0<t) (hp : 0≤p)
    (pt : 2*p≤t) (hc : 0≤c) (hs : t-p≤s) (reserve : u≤s)
    (high : 2*t+p/4≤s+c) (old : tail≤F t s+p/2)
    (cost : u≤c-p/2 ∨ t+p/2≤c) : u+tail ≤ F t (s+c) := by
  have id := increment (s:=s) (c:=c) ht
  have det : (u+p/2)*(2*t) ≤ (F t (s+c)-F t s)*(2*t) := by
    rw [id]
    rcases cost with small | large
    · have hc' : 2*t ≤ 2*s+c-t ∨ t+p/2≤c := by
        by_cases b : t+p/2≤c
        · exact Or.inr b
        · exact Or.inl (by linarith)
      rcases hc' with step | big
      · nlinarith [mul_nonneg hc (sub_nonneg.mpr step),
            mul_nonneg (show 0≤c-p/2-u by linarith) ht.le]
      · have prod := mul_nonneg (show 0≤c-t-p/2 by linarith)
            (show 0≤2*s+c by linarith)
        have extra := mul_nonneg hp (show 0≤2*s+c-2*t by linarith)
        nlinarith [mul_nonneg (show 0≤s-u by linarith) ht.le]
    · have prod := mul_nonneg (show 0≤c-t-p/2 by linarith)
          (show 0≤2*s+c by linarith)
      have extra := mul_nonneg hp (show 0≤2*s+c-2*t by linarith)
      nlinarith [mul_nonneg (show 0≤s-u by linarith) ht.le]
  have pos : 0<2*t := by linarith
  have bound := (le_of_mul_le_mul_right det pos)
  linarith

theorem terminal_layer {t p g c u : ℝ} (ht : 0<t) (hp : 0≤p)
    (high : 2*t+p/4≤g) (reserve : u+c≤g)
    (cost : (u≤c-p/2 ∧ c≤t+p/2) ∨ t+p/2≤c) : u≤F t g := by
  have gu : u ≤ g-t := by rcases cost with ⟨a,b⟩ | big <;> linarith
  have id : (F t g - (g-t))*(2*t) = 2*t+(g-2*t)*(g-t) := by
    unfold F
    field_simp
    ring
  have prod := mul_nonneg (show 0≤g-2*t by linarith) (show 0≤g-t by linarith)
  have result := nonneg_of_mul_nonneg_left (show 0≤(F t g-(g-t))*(2*t) by linarith)
       (show 0<2*t by linarith)
  linarith

theorem row_bound {t p y h r : ℝ} (ht : 0<t) (hp : 0<p)
    (hy : p≤y) (hh : h≤2*p) (cut : y<2*t+p/4)
    (loss : t*p*(r-1)<h*y-h^2/4) : r<5 := by
  have conc := mul_nonneg (show 0≤2*p-h by linarith)
    (show 0≤y-(2*p+h)/4 by linarith)
  have strict := mul_pos hp (show 0<2*t+p/4-y by linarith)
  by_contra! bad
  have nr := mul_nonneg (mul_pos ht hp).le (show 0≤r-5 by linarith)
  nlinarith [sq_nonneg p]

end PlanarTriangulation.FourCompanionRows
