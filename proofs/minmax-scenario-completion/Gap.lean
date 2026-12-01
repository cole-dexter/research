import Mathlib.Tactic

/-!
Cole Dexter and GPT 6.2 Astra. Arithmetic in the hardness reduction.
The scaled yes and no costs omit the common factor m / 2. This file
does not formalize the hypergraph hardness theorem or the scheduling reduction.
-/

namespace ScenarioGap

def yesCost (m q : ℚ) := q*(q+1)+m-1
def noCost (m q : ℚ) := q*(m*q+1)

theorem costIdentity (m q : ℚ) :
    m * yesCost m q - noCost m q = (m-1)*(q+m) := by
  unfold yesCost noCost
  ring

/-- Once q is at least m and εq exceeds 2(m−1), the gap exceeds m−ε. -/
theorem separates {m q ε : ℚ} (hm : 1 ≤ m) (hq : m ≤ q) (he : 0 < ε)
    (hsize : 2*(m-1) < ε*q) : (m-ε)*yesCost m q < noCost m q := by
  have hqpos : 0 < q := by linarith
  have h₁ : (m-1)*(q+m) ≤ (m-1)*(q+q) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h₂ := mul_lt_mul_of_pos_right hsize hqpos
  have h₃ : ε*(q*q) ≤ ε*yesCost m q := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt he)
    unfold yesCost
    nlinarith
  linarith only [costIdentity m q, h₁, h₂, h₃]

#print axioms costIdentity
#print axioms separates

end ScenarioGap
