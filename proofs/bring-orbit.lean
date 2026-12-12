import Mathlib

/-!
# The three fourth powers as an unordered triple

Cole Dexter (@cole-dexter) and GPT-6 via Codex.
For the Weber G, Weber g and cubic Bring methods the three values
are −c^4, e^4 and d^4 in the notation of the companion paper.
-/

namespace BringOrbit
noncomputable section

def F (x : ℂ) := 16 * (2-x)^4 / (x^2 * (1-x))
def J (x : ℂ) := 256 * (1-x+x^2)^3 / (x^2*(1-x)^2)
def resolvent (j h : ℂ) :=
  h^3 + (432-j)*h^2 + (207*j+62208)*h + (j-1728)^2

theorem reciprocal (x : ℂ) (hx : x ≠ 0) :
    F x⁻¹ = -(16 * (2*x-1)^4 / (x*(1-x))) := by
  unfold F
  by_cases h : 1 - x = 0
  · rw [show x = 1 by linear_combination -h]
    norm_num
  have hn : x-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h))
  field_simp
  ring

theorem complement (x : ℂ) :
    F (1-x) = 16 * (x+1)^4 / (x*(1-x)^2) := by
  unfold F
  rw [show 2-(1-x) = x+1 by ring, sub_sub_cancel, mul_comm ((1-x)^2)]

theorem stabilizer (x : ℂ) (hx : x ≠ 0) (hn : 1-x ≠ 0) :
    F (x/(x-1)) = F x := by
  have h : x-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn))
  unfold F
  rw [show 1-x/(x-1) = (-1)/(x-1) by field_simp; ring]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem factor (x h : ℂ) (hx : x ≠ 0) (hn : 1-x ≠ 0) :
    resolvent (J x) h = (h-F x)*(h-F x⁻¹)*(h-F (1-x)) := by
  rw [reciprocal x hx, complement]
  unfold resolvent J F
  field_simp
  ring

theorem roots (x h : ℂ) (hx : x ≠ 0) (hn : 1-x ≠ 0) :
    resolvent (J x) h = 0 ↔ h = F x ∨ h = F x⁻¹ ∨ h = F (1-x) := by
  rw [factor x h hx hn]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- The coefficient data from the three Bring methods give the entire cubic,
including any multiplicities at exceptional values of j. -/
theorem bring (k c d e : ℂ) (hk : k ≠ 0) (hn : 1-k^2 ≠ 0)
    (he : 4*(k^2+1)^2 + e^2*k*(k^2-1) = 0)
    (hc : 256*k^8 - 512*k^6 + (384+c^4)*k^4 - (128+c^4)*k^2 + 16 = 0)
    (hd : 256 - 512*k^2 + (384-d^4)*k^4 - (128-d^4)*k^6 + 16*k^8 = 0)
    (h : ℂ) :
    resolvent (J (k^2)) h = (h-d^4)*(h+c^4)*(h-e^4) := by
  have hx := pow_ne_zero 2 hk
  have h1 : F (k^2) = d^4 := by
    unfold F
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hx) hn)]
    linear_combination hd
  have h2 : F (k^2)⁻¹ = -c^4 := by
    rw [reciprocal _ hx, neg_inj, div_eq_iff (mul_ne_zero hx hn)]
    linear_combination hc
  have h3 : F (1-k^2) = e^4 := by
    rw [complement, div_eq_iff (mul_ne_zero hx (pow_ne_zero 2 hn))]
    have h4 : 4*(k^2+1)^2 = e^2*k*(1-k^2) := by linear_combination he
    linear_combination (4*(k^2+1)^2 + e^2*k*(1-k^2)) * h4
  rw [factor _ h hx hn, h1, h2, h3, sub_neg_eq_add]

end
end BringOrbit
