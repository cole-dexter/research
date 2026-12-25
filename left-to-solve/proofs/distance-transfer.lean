import Mathlib

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

namespace DistanceOrders

open Submodule

variable {ι α : Type*} [Fintype ι]

private theorem clear_rat_denominators (c : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : ι → ℤ, ∀ i, (b i : ℚ) = d * c i := by
  let d := ∏ i, (c i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (c i).den_pos
  have factors (i : ι) : ∃ m : ℕ, d = (c i).den * m :=
    Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i)
  choose m hm using factors
  refine ⟨d, hd, fun i => (m i : ℤ) * (c i).num, fun i => ?_⟩
  rw [hm i]
  push_cast
  rw [mul_comm (↑(c i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- Independence modulo two lets an integral vector in the rational row space
be reduced into the binary row space. -/
theorem transfer_mod_two (R : ι → α → ℤ) (v : α → ℤ)
    (hi : LinearIndependent (ZMod 2) (fun i a => (R i a : ZMod 2)))
    (hv : (fun a => (v a : ℚ)) ∈ span ℚ (Set.range fun i a => (R i a : ℚ))) :
    (fun a => (v a : ZMod 2)) ∈ span (ZMod 2) (Set.range fun i a => (R i a : ZMod 2)) := by
  classical
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp hv
  let d := Nat.find (clear_rat_denominators c)
  obtain ⟨hd, b, hb⟩ := Nat.find_spec (clear_rat_denominators c)
  change 0 < d at hd
  change ∀ i, (b i : ℚ) = d * c i at hb
  have hz (a : α) : ∑ i, b i * R i a = (d : ℤ) * v a := by
    apply Int.cast_injective (α := ℚ)
    have ha := congrFun hc a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
    push_cast
    simp_rw [hb, mul_assoc]
    rw [← Finset.mul_sum, ha]
  have hm : (∑ i, (b i : ZMod 2) • (fun a => (R i a : ZMod 2))) =
      (d : ZMod 2) • (fun a => (v a : ZMod 2)) := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 2)) (hz a)
  have hn : (d : ZMod 2) ≠ 0 := by
    intro e
    rw [e, zero_smul] at hm
    have he (i : ι) := Fintype.linearIndependent_iff.mp hi (fun j => (b j : ZMod 2)) hm i
    have hd2 : (2 : ℤ) ∣ d := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (d : ℤ) 2).mp (by simpa using e)
    have hb2 (i : ι) : (2 : ℤ) ∣ b i := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b i) 2).mp (he i)
    have hmin : d ≤ d / 2 := by
      apply Nat.find_min' (clear_rat_denominators c)
      refine ⟨by omega, fun i => b i / 2, fun i => ?_⟩
      have h1 : (↑(b i / 2) : ℚ) * 2 = b i := by
        exact_mod_cast Int.ediv_mul_cancel (hb2 i)
      have h2 : (↑(d / 2) : ℚ) * 2 = d := by
        exact_mod_cast show d / 2 * 2 = d by omega
      apply mul_right_cancel₀ (show (2 : ℚ) ≠ 0 by norm_num)
      rw [h1, hb, mul_right_comm, h2]
    omega
  rw [← inv_smul_smul₀ hn (fun a => (v a : ZMod 2)), ← hm]
  exact Submodule.smul_mem _ _ ((mem_span_range_iff_exists_fun (ZMod 2)).mpr
    ⟨fun i => (b i : ZMod 2), rfl⟩)

end DistanceOrders
