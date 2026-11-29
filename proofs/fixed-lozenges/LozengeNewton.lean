import LozengeInterpolation
import LozengeSamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Lozenge
open Polynomial

/-- Coefficients in the basis 1, x, choose(x,2) for the positive power sums.
Index zero is the first power sum. -/
def powerData : ℕ → ℤ × ℤ × ℤ
  | 0 => (0,0,3)
  | 1 => (6,-6,15)
  | 2 => (72,-66,87)
  | 3 => (702,-582,543)
  | 4 => (6300,-4770,3543)
  | 5 => (54108,-37866,23817)
  | _ => (0,0,0)

def powerValue (j : ℕ) (x : ℚ) : ℚ :=
  let (a,b,c) := powerData j
  (a:ℚ) + (b:ℚ)*x + (c:ℚ)*(x*(x-1)/2)

noncomputable def powerPoly (j : ℕ) : ℚ[X] :=
  let (a,b,c) := powerData j
  C (a:ℚ) + C (b:ℚ)*X + C (c:ℚ)*(X*(X-1)*C (1/2))

theorem powerPoly_eval (j : ℕ) (x : ℚ) : (powerPoly j).eval x = powerValue j x := by
  simp [powerPoly,powerValue,div_eq_mul_inv]

theorem powerPoly_degree (j : ℕ) : (powerPoly j).natDegree ≤ 2 := by
  have bound (a b c : ℚ) : (C a + C b*X + C c*(X*(X-1)*C (1/2))).natDegree ≤ 2 := by
    compute_degree!
  exact bound _ _ _

private def sampleRow (n : ℕ) : List ℕ :=
  match n with
  | 3 => [3,9,33,135,585,2619,11961]
  | 4 => [6,18,72,330,1632,8478,45546]
  | 5 => [10,30,126,612,3222,17880,102948]
  | _ => []

private theorem row_checked (j : Fin 3) : powerSums (3+j.val) 6 = sampleRow (3+j.val) := by
  fin_cases j
  · exact sample3
  · exact sample4
  · exact sample5

/-- The three deletion computations determine each quadratic from the table. -/
theorem powerPoly_unique (i : Fin 6) (p : ℚ[X]) (hp : p.natDegree ≤ 2)
    (sample : ∀ j : Fin 3, p.eval ((3+j.val : ℕ):ℚ) =
      ((powerSums (3+j.val) 6)[i.val+1]! : ℚ)) : p = powerPoly i.val := by
  apply eq_on_grid 3 hp (powerPoly_degree i.val)
  intro j
  rw [sample j,row_checked j,powerPoly_eval]
  clear sample hp p
  revert i j
  decide +kernel

/-- Newton's identities through order six, in the alternating-sign convention
for the positive deletion-ratio power sums. -/
def NewtonThroughSix (m q : ℕ → ℚ) : Prop :=
  m 0=1 ∧ ∀ k : Fin 6, ((k.val+1 : ℕ):ℚ)*m (k.val+1) =
    ∑ i ∈ Finset.range (k.val+1), (-1:ℚ)^i * q i * m (k.val-i)

/-- Newton's convolution of the six explicit quadratics gives both proposed
lozenge polynomials identically over the rationals. -/
theorem newton_formulas (x : ℚ) (m : ℕ → ℚ)
    (h : NewtonThroughSix m (fun j => powerValue j x)) :
    m 5 = fivePoly.eval x ∧ m 6 = sixPoly.eval x := by
  have m0 := h.1
  have e1 := h.2 (⟨0,by decide⟩ : Fin 6)
  norm_num [Finset.sum_range_succ,powerValue,powerData] at e1
  have m1 : m 1 = 3*x*(x-1)/2 := by
    rw [m0] at e1
    linear_combination (1/1:ℚ)*e1
  have e2 := h.2 (⟨1,by decide⟩ : Fin 6)
  norm_num [Finset.sum_range_succ,powerValue,powerData] at e2
  have m2 : m 2 = 3*(x-2)*(x-1)*(3*x^2+3*x-4)/8 := by
    rw [m0,m1] at e2
    linear_combination (1/2:ℚ)*e2
  have e3 := h.2 (⟨2,by decide⟩ : Fin 6)
  norm_num [Finset.sum_range_succ,powerValue,powerData] at e3
  have m3 : m 3 = (x-2)*(9*x^5-9*x^4-81*x^3+81*x^2+160*x-192)/16 := by
    rw [m0,m1,m2] at e3
    linear_combination (1/3:ℚ)*e3
  have e4 := h.2 (⟨3,by decide⟩ : Fin 6)
  norm_num [Finset.sum_range_succ,powerValue,powerData] at e4
  have m4 : m 4 = 3*(x-3)*(x-2)*(9*x^6+9*x^5-135*x^4-81*x^3+670*x^2+104*x-1216)/128 := by
    rw [m0,m1,m2,m3] at e4
    linear_combination (1/4:ℚ)*e4
  have e5 := h.2 (⟨4,by decide⟩ : Fin 6)
  norm_num [Finset.sum_range_succ,powerValue,powerData] at e5
  have m5 : m 5 = fivePoly.eval x := by
    rw [m0,m1,m2,m3,m4] at e5
    rw [fivePoly_eval]
    unfold fiveNumerator
    linear_combination (1/5:ℚ)*e5
  have e6 := h.2 (⟨5,by decide⟩ : Fin 6)
  norm_num [Finset.sum_range_succ,powerValue,powerData] at e6
  have m6 : m 6 = sixPoly.eval x := by
    rw [m0,m1,m2,m3,m4,m5] at e6
    rw [fivePoly_eval] at e6
    unfold fiveNumerator at e6
    rw [sixPoly_eval]
    unfold sixNumerator
    linear_combination (1/6:ℚ)*e6
  exact ⟨m5,m6⟩

/-- The three board evaluations and the quadratic degree bound determine both
counts for any sequence satisfying the six Newton convolution equations. -/
theorem newton_from_samples (x : ℚ) (p : ℕ → ℚ[X]) (m : ℕ → ℚ)
    (degree : ∀ i : Fin 6, (p i.val).natDegree ≤ 2)
    (values : ∀ (i : Fin 6) (j : Fin 3), (p i.val).eval ((3+j.val : ℕ):ℚ) =
      ((powerSums (3+j.val) 6)[i.val+1]! : ℚ))
    (h : NewtonThroughSix m (fun i => (p i).eval x)) :
    m 5 = fivePoly.eval x ∧ m 6 = sixPoly.eval x := by
  apply newton_formulas
  refine ⟨h.1,?_⟩
  intro k
  rw [h.2 k]
  apply Finset.sum_congr rfl
  intro i hi
  let j : Fin 6 := ⟨i,by have := Finset.mem_range.mp hi; have := k.isLt; omega⟩
  dsimp only
  rw [show p i = powerPoly i from powerPoly_unique j (p i) (degree j) (values j),powerPoly_eval]

end Lozenge
