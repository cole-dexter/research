import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Explicit obstructions at deficits of order r^(3/2) for the triangle-regular spectrum.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleSpectrum

/-- A chosen integral deficit between consecutive half-integer multiples of the degree. -/
def gapDeficit (r : ℕ) : ℕ := r*(2*(r.sqrt/64)+1)/4

private theorem midpoint_excludes (r t δ e : ℕ) (hmid : δ = r*(2*t+1)/4)
    (he : 2*e+3<r) (x : ℕ) :
    ¬ (|((2*δ : ℕ) : ℤ) - ((r*x : ℕ) : ℤ)| ≤ (e:ℤ)) := by
  intro near
  have lower : r*(2*t+1) ≤ 4*δ+3 := by rw [hmid]; omega
  have upper : 4*δ ≤ r*(2*t+1) := by rw [hmid]; omega
  rw [abs_le] at near
  push_cast at near
  by_cases lx : x≤t
  · have le := Nat.mul_le_mul_left r lx
    have lz : (r:ℤ)*(2*(t:ℤ)+1) ≤ 4*(δ:ℤ)+3 := by exact_mod_cast lower
    have ez : 2*(e:ℤ)+3 < (r:ℤ) := by exact_mod_cast he
    have hz : (r:ℤ)*x ≤ (r:ℤ)*t := by exact_mod_cast le
    linarith [near.2]
  · have le := Nat.mul_le_mul_left r (show t+1≤x by omega)
    have uz : 4*(δ:ℤ) ≤ (r:ℤ)*(2*(t:ℤ)+1) := by exact_mod_cast upper
    have ez : 2*(e:ℤ)+3 < (r:ℤ) := by exact_mod_cast he
    have hz : (r:ℤ)*((t:ℤ)+1) ≤ (r:ℤ)*x := by exact_mod_cast le
    linarith [near.1]

/-- For each r≥4096 we give an explicit deficit outside every quadratic-width
band around r times an integer, together with a lower bound for the deficit. -/
theorem gap_outside_bands (r : ℕ) (hr : 4096≤r) :
    r*r.sqrt ≤ 256*gapDeficit r ∧ gapDeficit r ≤ r.choose 2 ∧
      ∀ x : ℕ, ¬ (|((2*gapDeficit r : ℕ):ℤ) - ((r*x:ℕ):ℤ)| ≤
        (128*(1+gapDeficit r/r)^2 : ℕ)) := by
  let t := r.sqrt/64
  let δ := gapDeficit r
  have rt : 64 ≤ r.sqrt := Nat.le_sqrt.mpr (by omega)
  have ht : 1≤t := by dsimp [t]; omega
  have ta : 64*t ≤ r.sqrt := by dsimp [t]; omega
  have tb : r.sqrt < 64*(t+1) := by dsimp [t]; omega
  have hs : (32*(t+1))^2 ≤ r := by
    apply Nat.le_trans _ (Nat.sqrt_le' r)
    exact Nat.pow_le_pow_left (by omega) 2
  have hm : δ=r*(2*t+1)/4 := rfl
  have md : 4*δ ≤ r*(2*t+1) := by rw [hm]; omega
  have md' : r*(2*t+1) ≤ 4*δ+3 := by rw [hm]; omega
  have half : r*t ≤ 2*δ := by nlinarith [md']
  have small : δ ≤ r*t := by
    have hz := Nat.mul_le_mul_left r (show 2*t+1≤4*t by omega)
    nlinarith
  have hdiv : δ/r ≤ t := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<r)).mpr
    nlinarith
  have eBound : 128*(1+δ/r)^2 ≤ 128*(t+1)^2 := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have eGap : 2*(128*(1+δ/r)^2)+3 < r := by nlinarith [eBound,hs]
  refine ⟨?_,?_,midpoint_excludes r t δ _ hm eGap⟩
  · have bound := Nat.mul_le_mul_left r (show r.sqrt ≤ 128*t by omega)
    nlinarith
  · have rts := Nat.sqrt_le_self r
    rw [Nat.choose_two_right]
    have hsmall : δ ≤ r*(r-1)/2 := by
      have h1 : 2*t ≤ r-1 := by omega
      have h2 := Nat.mul_le_mul_left r h1
      rw [show r*(2*t)=2*(r*t) by ring] at h2
      omega
    exact hsmall

/-- With t chosen arbitrarily, the forbidden midpoint between two adjacent
product-graph deficits lies strictly inside their interval. -/
theorem interlaced_gap (r k : ℕ) (hr : 4096*(k+1)^2 ≤ r) :
    k*(r-k) < r*k+r/4 ∧ r*k+r/4 < (k+1)*(r-(k+1)) ∧
      ∀ x : ℕ, ¬ (|((2*(r*k+r/4) : ℕ):ℤ) - ((r*x:ℕ):ℤ)| ≤
        (128*(1+(r*k+r/4)/r)^2 : ℕ)) := by
  have kpos : 1≤(k+1)^2 := Nat.one_le_pow _ _ (by omega)
  have rpos : 0<r := by omega
  have kr : k+1 ≤ r := by nlinarith
  have prod₂ := Nat.sub_add_cancel kr
  have ksmall : 0 < r/4 := by nlinarith [Nat.mod_add_div r 4, Nat.mod_lt r (by decide : 0<4)]
  have eq : (r*k+r/4)/r = k := by
    rw [Nat.mul_add_div rpos]
    have lt : r/4 < r := Nat.div_lt_self rpos (by decide)
    simp [Nat.div_eq_of_lt lt]
  have mid : r*k+r/4 = r*(2*(2*k)+1)/4 := by
    rw [show r*(2*(2*k)+1) = 4*(r*k)+r by ring]
    omega
  have first : k*(r-k) ≤ r*k := by
    rw [Nat.mul_comm r k]
    exact Nat.mul_le_mul_left k (Nat.sub_le ..)
  refine ⟨by omega,?_,?_⟩
  · have h4 : 4*(r/4) ≤ r := by omega
    have heq := congrArg (fun v : ℕ => v*(k+1)) prod₂
    change (r-(k+1)+(k+1))*(k+1)=r*(k+1) at heq
    nlinarith
  · rw [eq]
    exact midpoint_excludes r (2*k) (r*k+r/4) _ mid (by nlinarith)

end TriangleSpectrum
