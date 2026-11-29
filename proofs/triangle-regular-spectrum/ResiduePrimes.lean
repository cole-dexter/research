import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-! Euclid's construction of arbitrarily large primes equal to two modulo three.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular

private theorem factor_two_mod_three (n : ℕ) (h : n%3=2) :
    ∃ p : ℕ, p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases prime : n.Prime
    · exact ⟨n,prime,dvd_refl n,h⟩
    obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤n)).mp prime
    have mod : (a%3)*(b%3)%3=2 := by simpa [← Nat.mul_mod,e] using h
    have al := Nat.mod_lt a (by decide : 0<3)
    have bl := Nat.mod_lt b (by decide : 0<3)
    have split : a%3=2 ∨ b%3=2 := by
      by_contra! neg
      have ar : a%3=0 ∨ a%3=1 := by omega
      have br : b%3=0 ∨ b%3=1 := by omega
      rcases ar with ar|ar <;> rcases br with br|br <;> simp [ar,br] at mod
    rcases split with left|right
    · obtain ⟨p,hp,d,res⟩ := ih a ha left
      exact ⟨p,hp,e ▸ dvd_mul_of_dvd_left d b,res⟩
    · obtain ⟨p,hp,d,res⟩ := ih b hb right
      exact ⟨p,hp,e ▸ dvd_mul_of_dvd_right d a,res⟩

theorem prime_two_mod_three_gt (N : ℕ) : ∃ p>N, p.Prime ∧ p%3=2 := by
  let M := 3*N.factorial-1
  have pos := Nat.factorial_pos N
  obtain ⟨p,prime,d,res⟩ := factor_two_mod_three M (by dsimp [M]; omega)
  refine ⟨p,?_,prime,res⟩
  by_contra! small
  have ff := Nat.dvd_factorial prime.pos small
  have triple : p ∣ 3*N.factorial := dvd_mul_of_dvd_right ff 3
  have one := Nat.dvd_sub triple d
  have unit : 3*N.factorial-M=1 := by dsimp [M]; omega
  rw [unit] at one
  exact prime.not_dvd_one one

end TriangleRegular
