import ChargeBalance

/-! # Determinants of qutrit Weyl sums with no affine line of frequencies

The nine amplitudes form three rows indexed by the cyclic shift. Within
a row the column labels the clock power. We use the ordering X^a Z^b,
with Z|j⟩ = w^j|j⟩ and X|j⟩ = |j+1⟩.
-/

namespace WernerWeylCap

open Matrix

abbrev Q := Fin 3
abbrev Amps := Q → Q → ℂ

/-- Local clock phases for a primitive cubic root `w`. -/
def phase (w : ℂ) (j : Q) : ℂ := ![1, w, -1-w] j

theorem phase_eq_power (w : ℂ) (root : w^2+w+1=0) (j : Q) : phase w j = w^j.val := by
  fin_cases j <;> norm_num [phase]
  linear_combination -root

/-- The actual entries of a qutrit Weyl sum in the computational basis. -/
def weyl (w : ℂ) (c : Amps) : Matrix Q Q ℂ := fun row col =>
  ∑ b, c (row-col) b * phase w (b*col)

/-- Vanishing of the three vertical and nine nonvertical line monomials. -/
def NoLine (c : Amps) : Prop :=
  (∀ a, c a 0 * c a 1 * c a 2 = 0) ∧
    (∀ b m, c 0 b * c 1 (b + m) * c 2 (b + 2*m) = 0)

private theorem cubic_expansion (w a b c d e f g h i : ℂ) (root : w^2+w+1=0) :
    (!![a+b+c, g+h*w+i*(-1-w), d+e*(-1-w)+f*w;
       d+e+f, a+b*w+c*(-1-w), g+h*(-1-w)+i*w;
       g+h+i, d+e*w+f*(-1-w), a+b*(-1-w)+c*w] : Matrix Q Q ℂ).det =
    a^3+b^3+c^3+d^3+e^3+f^3+g^3+h^3+i^3
    -3*(a*b*c+d*e*f+g*h*i+a*d*g+b*e*h+c*f*i)
    +3*(1+w)*(a*e*i+b*f*g+c*d*h)-3*w*(a*f*h+b*d*i+c*e*g) := by
  simp [Matrix.det_fin_three]
  linear_combination
    ((a+b+c)*((b-c)*(c-b)-(i-h)*(e-f))-
     (d+e+f)*((h-i)*(c-b)-(f-e)*(e-f))+
     (g+h+i)*((h-i)*(i-h)-(f-e)*(b-c)))*root

/-- Every no-line Weyl combination has determinant equal to its pure cubic
sum; coefficients are arbitrary complex numbers. -/
theorem cap_det (w : ℂ) (c : Amps) (root : w^2+w+1=0) (cap : NoLine c) :
    (weyl w c).det = ∑ a, ∑ b, c a b^3 := by
  let A : Matrix Q Q ℂ := !![
    c 0 0+c 0 1+c 0 2, c 2 0+c 2 1*w+c 2 2*(-1-w), c 1 0+c 1 1*(-1-w)+c 1 2*w;
    c 1 0+c 1 1+c 1 2, c 0 0+c 0 1*w+c 0 2*(-1-w), c 2 0+c 2 1*(-1-w)+c 2 2*w;
    c 2 0+c 2 1+c 2 2, c 1 0+c 1 1*w+c 1 2*(-1-w), c 0 0+c 0 1*(-1-w)+c 0 2*w]
  have actual : weyl w c = A := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp only [weyl, Fin.sum_univ_three]
    · change c 0 0 * 1 + c 0 1 * 1 + c 0 2 * 1 = _
      simp [A]
    · change c 2 0 * 1 + c 2 1 * w + c 2 2 * (-1-w) = _
      simp [A]
    · change c 1 0 * 1 + c 1 1 * (-1-w) + c 1 2 * w = _
      simp [A]
    · change c 1 0 * 1 + c 1 1 * 1 + c 1 2 * 1 = _
      simp [A]
    · change c 0 0 * 1 + c 0 1 * w + c 0 2 * (-1-w) = _
      simp [A]
    · change c 2 0 * 1 + c 2 1 * (-1-w) + c 2 2 * w = _
      simp [A]
    · change c 2 0 * 1 + c 2 1 * 1 + c 2 2 * 1 = _
      simp [A]
    · change c 1 0 * 1 + c 1 1 * w + c 1 2 * (-1-w) = _
      simp [A]
    · change c 0 0 * 1 + c 0 1 * (-1-w) + c 0 2 * w = _
      simp [A]
  rw [actual]
  have h := cubic_expansion w (c 0 0) (c 0 1) (c 0 2) (c 1 0) (c 1 1) (c 1 2)
    (c 2 0) (c 2 1) (c 2 2) root
  change A.det = _ at h
  rw [h]
  rcases cap with ⟨vertical, tilted⟩
  have l00 : c 0 0 * c 1 0 * c 2 0 = 0 := tilted 0 0
  have l01 : c 0 0 * c 1 1 * c 2 2 = 0 := tilted 0 1
  have l02 : c 0 0 * c 1 2 * c 2 1 = 0 := tilted 0 2
  have l10 : c 0 1 * c 1 1 * c 2 1 = 0 := tilted 1 0
  have l11 : c 0 1 * c 1 2 * c 2 0 = 0 := tilted 1 1
  have l12 : c 0 1 * c 1 0 * c 2 2 = 0 := tilted 1 2
  have l20 : c 0 2 * c 1 2 * c 2 2 = 0 := tilted 2 0
  have l21 : c 0 2 * c 1 0 * c 2 1 = 0 := tilted 2 1
  have l22 : c 0 2 * c 1 1 * c 2 0 = 0 := tilted 2 2
  rw [vertical 0, vertical 1, vertical 2, l00, l01, l02, l10, l11, l12, l20, l21, l22]
  simp only [Fin.sum_univ_three]
  ring

/-- A Schmidt-rank-at-most-two qutrit test with no affine line in its Weyl
support has at most half its squared coefficient mass at any one label. -/
theorem rank_two_cap_balance (w : ℂ) (c : Amps) (root : w^2+w+1=0) (cap : NoLine c)
    (rank : (weyl w c).rank ≤ 2) (p : Q × Q) :
    ‖c p.1 p.2‖^2 ≤ ∑ q ∈ Finset.univ.erase p, ‖c q.1 q.2‖^2 := by
  have hz : (weyl w c).det = 0 := by
    by_contra hn
    have hf := Matrix.rank_of_det_ne_zero hn
    simp [Q] at hf
    omega
  have h := (cap_det w c root cap).symm.trans hz
  rw [← Fintype.sum_prod_type (fun q : Q × Q => c q.1 q.2^3)] at h
  exact WernerChargeBalance.cube_square_balance Finset.univ (fun q : Q × Q => c q.1 q.2)
    p (Finset.mem_univ p) h

end WernerWeylCap
