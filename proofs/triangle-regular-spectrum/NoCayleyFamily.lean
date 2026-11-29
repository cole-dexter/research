import InfiniteOffsets
import GroupOffset
import ResiduePrimes

/-! Unboundedly many triangle-degree pairs realized by graphs and
excluded over every finite Cayley group.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular

theorem prime_degree_no_cayley {p : ℕ} (lower : 201≤p)
    (prime : p.Prime) (residue : p%3=2) :
    FirstOffset.Realized (6*(p-1)) (fifthCount (p-1)) ∧
      ¬ CayleyRealizes (6*(p-1)) (fifthCount (p-1)) := by
  have h : 200≤p-1 := by omega
  constructor
  · exact (dense_abelian_separation h).1
  · exact offset_sixteen_no_cayley_six_prime (fifth_band (by omega))
      (by omega) (by omega) prime residue

theorem unbounded_no_cayley (N : ℕ) :
    ∃ r>N, ∃ c, FirstOffset.Realized r c ∧ ¬ CayleyRealizes r c := by
  obtain ⟨p,hp,prime,residue⟩ := prime_two_mod_three_gt (N+200)
  refine ⟨6*(p-1),by omega,fifthCount (p-1),prime_degree_no_cayley (by omega) prime residue⟩

#print axioms prime_degree_no_cayley
#print axioms unbounded_no_cayley
end TriangleRegular
