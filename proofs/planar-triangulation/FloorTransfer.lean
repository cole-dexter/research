import Mathlib

/-! Integer floor arithmetic for the conditional five-point planar transfer. -/

namespace PlanarFloorTransfer

def numerator (z : ℤ) : ℤ := z ^ 2 - 5 * z + 14

/-- Euclidean integer division is the floor, including on negative inputs. -/
def envelope (z : ℤ) : ℤ := numerator z / 10

theorem envelope_add_five (z : ℤ) : envelope (z + 5) = envelope z + z := by
  have h : numerator (z + 5) = numerator z + 10 * z := by unfold numerator; ring
  simp only [envelope, h]
  omega

theorem envelope_mono {x y : ℤ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    envelope x ≤ envelope y := by
  have hn : numerator x ≤ numerator y := by
    unfold numerator
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y + x - 5 by omega)]
  unfold envelope
  omega

/-- For an empty interior there is no growth estimate to apply. For a nonempty
one, its true growth g can be replaced by the upper bound y. -/
theorem interior_envelope {i y : ℤ} (hy : 4 ≤ y)
    (interior : i = 0 ∨ ∃ g : ℤ, 4 ≤ g ∧ g ≤ y ∧ i ≤ envelope g) :
    i ≤ envelope y := by
  rcases interior with rfl | ⟨g,hg,hgy,hi⟩
  · have h : (0 : ℤ) ≤ envelope 4 := by decide
    exact h.trans (envelope_mono (by decide) hy)
  · exact hi.trans (envelope_mono (by omega) hgy)

private theorem numerator_mod_ten (q z : ℤ) :
    numerator (10*q+z) % 10 = numerator z % 10 := by
  have h : numerator (10*q+z) = numerator z + (10*q^2 + 2*q*z - 5*q)*10 := by
    unfold numerator
    ring
  simp [h]

private theorem residue_four (z : ℤ) :
    4 ≤ numerator (z+4) % 10 + numerator z % 10 := by
  let q := z / 10
  let j := z % 10
  have hz : z = 10*q+j := by dsimp [q,j]; omega
  have ha : numerator (z+4) % 10 = numerator (j+4) % 10 := by
    calc
      _ = numerator (10*q+(j+4)) % 10 := by rw [← add_assoc  (10*q) j 4, ← hz]
      _ = _ := numerator_mod_ten q (j+4)
  have hb : numerator z % 10 = numerator j % 10 := by
    calc
      _ = numerator (10*q+j) % 10 := congrArg (fun w => numerator w % 10) hz
      _ = _ := numerator_mod_ten q j
  rw [ha, hb]
  have hj : 0 ≤ j := Int.emod_nonneg _ (by decide)
  have hj' : j ≤ 9 := by dsimp [j]; omega
  interval_cases j <;> decide

/-- Exact slack against two floor envelopes, before the cardinality clip. -/
theorem floor_slack (a b : ℤ) :
    (a+b-5)^2 - 20*(envelope a + envelope b - 2) =
      9 - (a-b)^2 + 2 * (numerator a % 10 + numerator b % 10) := by
  have ha : numerator a % 10 + 10 * envelope a = numerator a := by
    unfold envelope; omega
  have hb : numerator b % 10 + 10 * envelope b = numerator b := by
    unfold envelope; omega
  unfold numerator at ha hb ⊢
  linarith only [ha, hb]

/-- Transfer from point growth to the squared triangulation inequality. -/
theorem squared_transfer (n i x y : ℤ) (hx : 4 ≤ x) (hy : 5 ≤ y)
    (hpoints : n ≤ envelope x) (hinterior : i ≤ envelope y)
    (hcard : n ≤ i + y - 2) (hin : i ≤ n) :
    20*(n+i-2) ≤ (x+y-5)^2 := by
  let a := min x (y+5)
  let b := min y a
  have ha₁ : a ≤ x := min_le_left _ _
  have ha₂ : a ≤ y+5 := min_le_right _ _
  have hb₁ : b ≤ y := min_le_left _ _
  have hb₂ : b ≤ a := min_le_right _ _
  have ha₃ : 4 ≤ a := le_min hx (by omega)
  have hb₃ : 4 ≤ b := le_min (by omega) ha₃
  have hd : a-b ≤ 5 := by dsimp [b]; omega
  have hn : n ≤ envelope a := by
    rcases le_total x (y+5) with h | h
    · simpa [a,min_eq_left h] using hpoints
    · simp only [a,min_eq_right h,envelope_add_five]; omega
  have hi : i ≤ envelope b := by
    rcases le_total y a with h | h
    · simpa [b,min_eq_left h] using hinterior
    · simpa [b,min_eq_right h] using hin.trans hn
  have ha_mod := Int.emod_nonneg (numerator a) (show (10 : ℤ) ≠ 0 by decide)
  have hb_mod := Int.emod_nonneg (numerator b) (show (10 : ℤ) ≠ 0 by decide)
  have hsl := floor_slack a b
  have hclip : 20*(n+i-2) ≤ (a+b-5)^2 := by
    by_cases h3 : a-b ≤ 3
    · have hs : (a-b)^2 ≤ 9 := by nlinarith [mul_nonneg (show 0 ≤ 3-(a-b) by omega) (show 0 ≤ 3+(a-b) by omega)]
      linarith
    by_cases h4 : a-b = 4
    · have hres : 4 ≤ numerator a % 10 + numerator b % 10 := by
        simpa only [show a = b+4 by omega] using residue_four b
      rw [h4] at hsl
      linarith
    · have h5 : a-b = 5 := by omega
      have hby : b = y := by dsimp [b] at *; omega
      have hshift : envelope a = envelope b + b := by
        simpa only [show a = b+5 by omega] using envelope_add_five b
      rw [h5] at hsl
      linarith
  have ht : 0 ≤ (x+y-5)-(a+b-5) := by omega
  exact hclip.trans (by nlinarith [mul_nonneg ht (show 0 ≤ (x+y-5)+(a+b-5) by omega)])

/-- Square-root conclusion with the five triangles of the fixed summand. -/
theorem sqrt_transfer (n i x y : ℤ) (hbase : 0 ≤ n+i-2) (hx : 4 ≤ x) (hy : 5 ≤ y)
    (hpoints : n ≤ envelope x) (hinterior : i ≤ envelope y)
    (hcard : n ≤ i + y - 2) (hin : i ≤ n) :
    Real.sqrt ((n:ℝ)+i-2) + Real.sqrt 5 ≤ Real.sqrt ((n:ℝ)+i-2+x+y) := by
  have hs := squared_transfer n i x y hx hy hpoints hinterior hcard hin
  have hs' : 20*((n:ℝ)+i-2) ≤ ((x:ℝ)+y-5)^2 := by exact_mod_cast hs
  have h₀ : 0 ≤ (n:ℝ)+i-2 := by exact_mod_cast hbase
  have h₁ : 0 ≤ (x:ℝ)+y-5 := by exact_mod_cast (show 0 ≤ x+y-5 by omega)
  have hprod : (2 * Real.sqrt ((n:ℝ)+i-2) * Real.sqrt 5)^2 =
      20*((n:ℝ)+i-2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h₀, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    ring
  have hcross : 2 * Real.sqrt ((n:ℝ)+i-2) * Real.sqrt 5 ≤ (x:ℝ)+y-5 := by
    apply (sq_le_sq₀ (by positivity) h₁).1
    rwa [hprod]
  apply (Real.le_sqrt (by positivity) (by linarith)).2
  nlinarith [Real.sq_sqrt h₀, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

end PlanarFloorTransfer

#print axioms PlanarFloorTransfer.squared_transfer
#print axioms PlanarFloorTransfer.sqrt_transfer
