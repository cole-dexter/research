import OMAStatements.S_oeis_a336701

/-! Necessary and sufficient arithmetic tests for an even term of OEIS A336701. -/
namespace A336701Bounds
open OMA.S_oeis_a336701

private theorem reconstruct (n : ℕ) : 2 ^ n.factorization 2 * oddPart n = n := by
  rw [mul_comm, oddPart, Nat.div_mul_cancel (Nat.ordProj_dvd n 2)]

private theorem oddPart_of_odd {n : ℕ} (h : Odd n) : oddPart n = n := by
  rw [oddPart, Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ n from by obtain ⟨t, rfl⟩ := h; omega)]
  simp

private theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) :=
  Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn)

private theorem sigma_pos {k : ℕ} (hk : 0 < k) : 0 < sigma k := by
  unfold sigma
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.one_mem_divisors.mpr hk.ne', by decide⟩

/-- For even positive inputs, odd-part equality is equivalent to an exact
power-of-two multiple. The exponent on the left fixes its normalization. -/
theorem even_test {k : ℕ} (hk : 0 < k) (he : Even k) :
    oddPart (1 + oddPart (sigma k)) = oddPart (1 + k) ↔
    ∃ b : ℕ, 0 < b ∧ 1 + oddPart (sigma k) = 2 ^ b * (1+k) := by
  have ho : Odd (1+k) := by obtain ⟨t, rfl⟩ := he; exact ⟨t, by omega⟩
  rw [oddPart_of_odd ho]
  constructor
  · intro h
    let n := 1 + oddPart (sigma k)
    have hn : 0 < n := by dsimp [n]; omega
    have hnEven : 2 ∣ n := by
      obtain ⟨s, hs⟩ := oddPart_odd (sigma_pos hk).ne'
      exact ⟨s+1, by dsimp [n]; omega⟩
    refine ⟨n.factorization 2, Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' hnEven, ?_⟩
    exact ((reconstruct n).symm.trans (by rw [show oddPart n = 1+k from h]))
  · rintro ⟨b, _, hb⟩
    rw [hb]
    exact Nat.ordCompl_pow_mul_of_not_dvd b Nat.prime_two (by obtain ⟨t, ht⟩ := ho; omega)

/-- Every odd common divisor divides the Mersenne number belonging to the
outer power of two. -/
theorem odd_common_divisor {k b d : ℕ} (hb : 1 + oddPart (sigma k) = 2 ^ b * (1 + k))
    (hd : Odd d) (hk : d ∣ k) (hs : d ∣ sigma k) : d ∣ 2^b - 1 := by
  have hodd : d ∣ oddPart (sigma k) :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hs (by obtain ⟨t, ht⟩ := hd; omega)
  have hp : 0 < 2 ^ b := by positivity
  have hshape : oddPart (sigma k) = 2 ^ b * k + (2^b-1) := by
    rw [Nat.mul_add, Nat.mul_one] at hb
    omega
  rw [hshape] at hodd
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hk (2^b))).mpr hodd

/-- The complete odd gcd bound, including multiplicities. -/
theorem odd_gcd_dvd_mersenne {k b : ℕ} (hk : 0 < k)
    (hb : 1 + oddPart (sigma k) = 2 ^ b * (1 + k)) :
    oddPart (Nat.gcd k (sigma k)) ∣ 2^b - 1 := by
  have hg : Nat.gcd k (sigma k) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hk).ne'
  have hd : oddPart (Nat.gcd k (sigma k)) ∣ Nat.gcd k (sigma k) := Nat.ordCompl_dvd _ _
  exact odd_common_divisor hb (oddPart_odd hg) (hd.trans (Nat.gcd_dvd_left _ _))
    (hd.trans (Nat.gcd_dvd_right _ _))

/-- The dyadic exponent in the exact divisor-sum equation is canonical.
In particular the divisor sum is strictly greater than the corresponding
power-of-two multiple of the input. -/
theorem even_sigma_bound {k : ℕ} (hk : 0 < k) (he : Even k)
    (ht : oddPart (1 + oddPart (sigma k)) = oddPart (1 + k)) :
    ∃ b : ℕ, 0 < b ∧
      sigma k = 2 ^ ((sigma k).factorization 2 + b) * k +
        2 ^ (sigma k).factorization 2 * (2 ^ b - 1) ∧
      2 ^ ((sigma k).factorization 2 + b) * k < sigma k ∧
      oddPart (Nat.gcd k (sigma k)) ∣ 2^b - 1 := by
  obtain ⟨b,hb,eq⟩ := (even_test hk he).mp ht
  refine ⟨b,hb,?_,?_,odd_gcd_dvd_mersenne hk eq⟩
  all_goals
    have hp : 1 < 2^b := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hb.ne'
    have hD : oddPart (sigma k) = 2^b*k + (2^b-1) := by
      rw [Nat.mul_add, Nat.mul_one] at eq
      omega
    have h := reconstruct (sigma k)
    rw [hD, Nat.mul_add, ← Nat.mul_assoc, ← pow_add] at h
  · exact h.symm
  · have hpos : 0 < 2 ^ (sigma k).factorization 2 * (2 ^ b - 1) := Nat.mul_pos (by positivity) (by omega)
    omega

/-- The odd part of the divisor sum after restoring a power of two. -/
theorem odd_sigma_two_pow_mul (e : ℕ) {u : ℕ} (hu : Odd u) :
    oddPart (sigma (2^e * u)) = (2^(e+1)-1) * oddPart (sigma u) := by
  have hc : Nat.Coprime (2^e) u := (Nat.coprime_two_left.mpr hu).pow_left e
  have hs : sigma (2^e * u) = sigma (2^e) * sigma u := hc.sum_divisors_mul
  have hp : sigma (2^e) = 2^(e+1)-1 := by
    rw [sigma, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      Nat.geomSum_eq (by decide : 2 ≤ 2)]
    simp
  have hm : Odd (2^(e+1)-1) := by
    refine ⟨2^e-1,?_⟩
    have : 0 < 2^e := by positivity
    rw [pow_succ]
    omega
  rw [hs, hp, show ∀ a c, oddPart (a*c) = oddPart a * oddPart c from fun a c => Nat.ordCompl_mul a c 2,
    oddPart_of_odd hm]

/-- Fixing the odd core and the outer dyadic exponent gives an exact linear
test for the power of two in a putative even input. -/
theorem odd_core_test {u e : ℕ} (hu : Odd u) (he : 0 < e) :
    oddPart (1 + oddPart (sigma (2^e * u))) = oddPart (1 + 2^e * u) ↔
    ∃ b : ℕ, 0 < b ∧
      2^b * u < 2 * oddPart (sigma u) ∧
      2^e * (2 * oddPart (sigma u) - 2^b * u) = oddPart (sigma u) + 2^b - 1 := by
  have hup : 0 < u := by obtain ⟨t, ht⟩ := hu; omega
  have hpow : 0 < 2^e := by positivity
  have hk : 0 < 2^e*u := Nat.mul_pos hpow hup
  have hev : Even (2^e * u) := by
    exact even_iff_two_dvd.mpr ((dvd_pow_self 2 he.ne').trans (dvd_mul_right _ _))
  rw [even_test hk hev, odd_sigma_two_pow_mul e hu, pow_succ]
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  have hB : 1 < 2^b := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hb.ne'
  have hm : 1 ≤ 2^e*2 := by omega
  have hlin : (2 ^ e * 2 - 1) * oddPart (sigma u) + oddPart (sigma u) =
      2^e * (2 * oddPart (sigma u)) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_assoc]
    exact Nat.sub_add_cancel (by nlinarith)
  have hrhs : 2^b * (1 + 2^e * u) = 2^b + 2^e * (2^b*u) := by ring
  rw [hrhs]
  constructor
  · intro h
    have hlt : 2^b*u < 2 * oddPart (sigma u) := by
      by_contra! hbad
      have := Nat.mul_le_mul_left (2^e) hbad
      omega
    refine ⟨hlt, ?_⟩
    rw [Nat.mul_sub]
    omega
  · rintro ⟨hlt, hl⟩
    rw [Nat.mul_sub] at hl
    have := Nat.mul_le_mul_left (2^e) hlt.le
    omega
end A336701Bounds
