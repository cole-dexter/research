import GroupPositiveOffset
import SixPrimePositive

namespace TriangleRegular

/-- At an order six times a prime, finite-group Cayley realization of the
dense offset exists exactly for primes equal to one modulo three. -/
theorem offset_sixteen_group_iff_prime {r c p : ℕ} (band : 2*(r.choose 2-c)+16=5*r)
    (large : 1200≤r) (order : r+6=6*p) (prime : p.Prime) :
    CayleyRealizes r c ↔ p%3=1 := by
  constructor
  · intro yes
    have nt : p%3 ≠ 2 := fun h => offset_sixteen_no_cayley_six_prime band large order prime h yes
    have nz : p%3 ≠ 0 := by
      intro h
      have d : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      have alt := (Nat.dvd_prime prime).mp d
      omega
    omega
  · intro res
    obtain ⟨G,g,F,D,S,card,sparse⟩ := cayley_five_two_six_mul_prime p prime res
    exact group_offset_of_sparse S sparse (card.trans order.symm) band large

#print axioms offset_sixteen_group_iff_prime
end TriangleRegular
