import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Abs

/-! Co-authors and owners: Cole Dexter and GPT 6.2 Astra.

 Arithmetic of the triangle-deficit bands.  All counting hypotheses are natural
number statements.  The conclusion uses the integer distance of twice the
deficit from a multiple of the graph degree. -/

namespace TriangleSpectrum

/-- A block of size `q` with constant outside degree `a` and constant internal
nondegree `f` accounts for the deficit up to the displayed quadratic error. -/
def LocalSpectrumData (r δ T : ℕ) : Prop :=
  ∃ a f q : ℕ, a ≤ T ∧ f ≤ T ∧ q+a = r+1+f ∧
    2*δ ≤ q*f + 2*(r+1)*a ∧ q*f + 2*(r+1)*a ≤ 2*δ + 6*T^2

/-- Two integer outside degrees with the same class edge count must agree
when the uncertainty is smaller than the spacing between successive degrees. -/
theorem constant_of_close {s T δ d a b : ℕ} (narrow : 3*T^2 < s)
    (al : 2*δ ≤ d + 2*s*a) (au : d + 2*s*a ≤ 2*δ+6*T^2)
    (bl : 2*δ ≤ d + 2*s*b) (bu : d + 2*s*b ≤ 2*δ+6*T^2) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have step := Nat.mul_le_mul_left (2*s) (show a+1 ≤ b by omega)
    nlinarith
  · exact h
  · have step := Nat.mul_le_mul_left (2*s) (show b+1 ≤ a by omega)
    nlinarith

theorem block_band {r δ T L a f q : ℕ} (small : T ≤ 4*L)
    (positive : 1 ≤ L) (ha : a≤T) (hf : f≤T) (hsize : q+a=r+1+f)
    (hlo : 2*δ ≤ q*f+2*(r+1)*a) (hup : q*f+2*(r+1)*a ≤ 2*δ+6*T^2) :
    2*δ ≤ r*(2*a+f)+128*L^2 ∧ r*(2*a+f) ≤ 2*δ+128*L^2 := by
  have he : q*f + a*f = (r+1)*f + f*f := by
    have h := congrArg (· * f) hsize
    simpa only [Nat.add_mul] using h
  have hff := Nat.mul_le_mul hf hf
  have haf := Nat.mul_le_mul ha hf
  have hTT := Nat.mul_le_mul small small
  have hLL := Nat.mul_le_mul_left L positive
  constructor <;> nlinarith

/-- A degree r with a realization has twice its deficit within the indicated
distance of an integer multiple of r. In the complementary large-error regime,
rounding alone suffices. The quotient on the right is natural-number division. -/
theorem bands_of_local (r δ : ℕ) (hr : 0 < r)
    (localData : ∀ T : ℕ, T = 4*δ/(r+1) → 100*δ ≤ (r+1)^2 →
      3*T^2 < r+1 → LocalSpectrumData r δ T) :
    ∃ x : ℕ, |((2*δ : ℕ) : ℤ) - ((r*x : ℕ) : ℤ)| ≤ (128*(1+δ/r)^2 : ℕ) := by
  let L := 1+δ/r
  have hL : 1 ≤ L := Nat.le_add_right _ _
  have hLL := Nat.mul_le_mul_left L hL
  have hδ : δ < r*L := by
    have hm := Nat.mod_lt δ hr
    have hd := Nat.mod_add_div δ r
    dsimp [L]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  suffices h : ∃ x : ℕ, 2*δ ≤ r*x+128*L^2 ∧ r*x ≤ 2*δ+128*L^2 by
    obtain ⟨x,lo,hi⟩ := h
    refine ⟨x, abs_le.mpr ⟨?_,?_⟩⟩
    · have b : ((r*x : ℕ) : ℤ) ≤ ((2*δ : ℕ) : ℤ) + ((128*L^2 : ℕ) : ℤ) := by exact_mod_cast hi
      change -((128*L^2 : ℕ) : ℤ) ≤ _
      omega
    · have b : ((2*δ : ℕ) : ℤ) ≤ ((r*x : ℕ) : ℤ) + ((128*L^2 : ℕ) : ℤ) := by exact_mod_cast lo
      change _ ≤ ((128*L^2 : ℕ) : ℤ)
      omega
  by_cases far : r ≤ 100*L^2
  · refine ⟨(2*δ)/r, ?_, ?_⟩
    · have := Nat.mod_lt (2*δ) hr
      have := Nat.mod_add_div (2*δ) r
      omega
    · have := Nat.mod_add_div (2*δ) r
      omega
  · let T := 4*δ/(r+1)
    have hT : T ≤ 4*L := by
      apply Nat.div_le_of_le_mul
      nlinarith
    have hTT := Nat.mul_le_mul hT hT
    have hbase : 100*L ≤ r := by nlinarith
    have hprod := Nat.mul_le_mul_left r hbase
    obtain ⟨a,f,q,ha,hf,hsize,hlo,hup⟩ := localData T rfl (by nlinarith) (by nlinarith)
    exact ⟨2*a+f,block_band hT hL ha hf hsize hlo hup⟩

end TriangleSpectrum
