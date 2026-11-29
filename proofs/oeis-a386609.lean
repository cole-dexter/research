import Std

/-!
# Alternating block sums of decimal powers

Pieter Post's OEIS entries A390112 and A386609 ask for an exponent whose
alternating base-1000 or base-100 block sum returns the input. This file
proves a general identity for decimal powers and corrects the A386609
table entry at n = 1000. The A390112 obstruction was also established by
npnelson in lefttosolve2/open-math-agents pull request 46640.

Co-authors and owners are Cole Dexter and GPT 6.2 Astra.
-/

namespace DecimalBlockSum

/-- Alternating digit sum from the units place. The second branch defines
the zero case and supplies a convention for bases below two. -/
def alternating (B n : Nat) : Int :=
  if _h : 1 < B ∧ 0 < n then
    (n % B : Nat) - alternating B (n / B)
  else (n : Int)
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 _h.1

def blockSum (B n : Nat) : Nat := (alternating B n).natAbs

/-- Evaluate a base-B digit list ordered from least to most significant. -/
def ofDigits (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * ofDigits B ds

/-- Signed sum of a list of blocks, beginning with a positive sign. -/
def alternatingList : List Nat → Int
  | [] => 0
  | d :: ds => (d : Int) - alternatingList ds

/-- Agreement with the alternating sum in the sequence definition, for every
base-B representation whose digits are in range, including padded ones. -/
theorem alternating_ofDigits {B : Nat} (hB : 1 < B) (ds : List Nat)
    (hds : ∀ d ∈ ds, d < B) :
    alternating B (ofDigits B ds) = alternatingList ds := by
  induction ds with
  | nil => simp [ofDigits, alternatingList, alternating]
  | cons d ds ih =>
    have hd := hds d (by simp)
    have htail := ih (fun a ha => hds a (by simp [ha]))
    simp only [ofDigits, alternatingList]
    rw [alternating]
    split
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd,
          Nat.zero_add, htail]
    · rename_i h
      have hzero : d + B * ofDigits B ds = 0 := by omega
      have hproduct : B * ofDigits B ds = 0 := by omega
      have hz : ofDigits B ds = 0 := (Nat.mul_eq_zero.mp hproduct).resolve_left (by omega)
      have hd0 : d = 0 := by omega
      rw [hz, alternating] at htail
      have halt : alternatingList ds = 0 := by simpa using htail.symm
      simp [hd0, hz, halt]

theorem blockSum_single {B c : Nat} (hc : c < B) : blockSum B c = c := by
  unfold blockSum
  rw [alternating]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, alternating]
    simp
  · simp

theorem blockSum_shift {B c : Nat} (hB : 1 < B) (hc : 0 < c) :
    blockSum B (c * B) = blockSum B c := by
  unfold blockSum
  rw [alternating]
  have hp : 0 < B := by omega
  have hm : 0 < c * B := Nat.mul_pos hc hp
  simp [hB, hm, Nat.mul_div_cancel _ hp]

theorem blockSum_single_shifted {B c : Nat} (hB : 1 < B)
    (hc : 0 < c) (hcB : c < B) (q : Nat) : blockSum B (c * B ^ q) = c := by
  induction q with
  | zero => simpa using blockSum_single hcB
  | succ q ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc,
      blockSum_shift hB (Nat.mul_pos hc (Nat.pow_pos (by omega))), ih]

theorem decimal_power {w : Nat} (hw : 0 < w) (e : Nat) :
    blockSum (10 ^ w) (10 ^ e) = 10 ^ (e % w) := by
  have hrepr : (10 : Nat)^e = 10^(e % w) * (10^w)^(e / w) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
  rw [hrepr]
  exact blockSum_single_shifted
    (Nat.one_lt_pow (by omega) (by decide))
    (Nat.pow_pos (by decide))
    (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hw)) _

/-- Every power of a multiple-digit decimal power keeps a single nonzero
block smaller than the original number. -/
theorem no_return {w t : Nat} (hw : 0 < w) (ht : w ≤ t) (b : Nat) :
    blockSum (10 ^ w) ((10 ^ t) ^ b) < 10 ^ t := by
  rw [← Nat.pow_mul, decimal_power hw]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hw) ht)

def proposed (B : Nat) : Prop :=
  ∀ n : Nat, (∀ k : Nat, 0 < k → n ≠ B ^ k) →
    ∃ b : Nat, 2 ≤ b ∧ blockSum B (n ^ b) = n

theorem decimal_obstruction {w t : Nat} (hw : 0 < w) (ht : w ≤ t)
    (hn : ¬ w ∣ t) : ¬ proposed (10 ^ w) := by
  intro h
  have hex : ∀ k : Nat, 0 < k → 10 ^ t ≠ (10 ^ w) ^ k := by
    intro k _ eqn
    rw [← Nat.pow_mul] at eqn
    have he : t = w * k := by
      by_cases hlt : t < w * k
      · exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 10) hlt) eqn)
      by_cases hgt : w * k < t
      · exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 10) hgt) eqn.symm)
      omega
    exact hn ⟨k, he⟩
  obtain ⟨b, _, hreturn⟩ := h (10^t) hex
  exact Nat.ne_of_lt (no_return hw ht b) hreturn

theorem A390112_refuted : ¬ proposed 1000 :=
  decimal_obstruction (w := 3) (t := 4) (by decide) (by decide) (by decide)

theorem A386609_refuted : ¬ proposed 100 :=
  decimal_obstruction (w := 2) (t := 3) (by decide) (by decide) (by decide)

/-- No exponent produces the claimed return at the published A386609
table index 1000, so its zero-if-none convention sets a(1000) to zero. -/
theorem A386609_no_exponent (b : Nat) : blockSum 100 (1000 ^ b) < 1000 :=
  no_return (w := 2) (t := 3) (by decide) (by decide) b

/-- The exponent 3 listed in the table gives 10. -/
theorem A386609_cube : blockSum 100 (1000 ^ 3) = 10 :=
  decimal_power (w := 2) (by decide) 9

end DecimalBlockSum
