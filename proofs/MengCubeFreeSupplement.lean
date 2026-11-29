import MengCubeFree

/-!
# Nonzero generators in Meng's multiplier conjecture

Meng's journal article, §4.1, writes its multiplier family with nonzero generators.
The original bounds and counterexamples in `MengCubeFree` are by Cole Dexter and
Gemini 4 Neon. Cole Dexter and GPT 6.2 Astra contributed this convention bridge and checked the
finite cube witness for the joint revision. The size-33 example and its five
generators were published by @hypnopump on July 26, 2026:
https://gist.github.com/hypnopump/8a369af584796b25c9af586b4fe39385/664769b92bcfa2007c4c88d559ca94d5b6f20559
-/

namespace MengCubeFree

/-- Avoid every multiplier pattern with a nonzero generator. -/
def IsNonzeroMultipleFree {N : ℕ} (d : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ k < d ∧ (k : ZMod N) * x ∉ A

/-- Pull back to the double cover and remove its zero. A generator in the kernel
has double zero, and each original point has two distinct lifts. -/
theorem lift_nonzero_multiple_free {N d : ℕ} [NeZero N] (hd : 3 ≤ d)
    (A : Finset (ZMod N)) (hA : IsNonzeroMultipleFree d A) :
    ∃ B : Finset (ZMod (2*N)), IsMultipleFree d B ∧ 2*A.card ≤ B.card+1 := by
  classical
  let π := ZMod.castHom (dvd_mul_left N 2) (ZMod N)
  let C : Finset (ZMod (2*N)) := Finset.univ.filter (fun x => π x ∈ A)
  refine ⟨C.erase 0, ?_, ?_⟩
  · intro x
    by_cases hx : π x = 0
    · have ndiv : N ∣ x.val := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simpa only [← map_natCast π, ZMod.natCast_zmod_val] using hx
      have doubled : (2 : ZMod (2*N))*x = 0 := by
        have h := (ZMod.natCast_eq_zero_iff (2*x.val) (2*N)).mpr (Nat.mul_dvd_mul_left 2 ndiv)
        simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using h
      exact ⟨2, by decide, by omega, by simp [doubled]⟩
    · obtain ⟨k, hk, hkd, miss⟩ := hA (π x) hx
      refine ⟨k, hk, hkd, fun mem => miss ?_⟩
      have img := (Finset.mem_filter.mp (Finset.mem_of_mem_erase mem)).2
      simpa only [map_mul, map_natCast] using img
  · let lift : ZMod N × Bool → ZMod (2*N) :=
      fun p => ((p.1.val + if p.2 then N else 0 : ℕ) : ZMod (2*N))
    have lift_val (x : ZMod N) (b : Bool) :
        (lift (x,b)).val = x.val + if b then N else 0 := by
      apply ZMod.val_natCast_of_lt
      have := x.val_lt
      cases b <;> simp <;> omega
    have reduce (x : ZMod N) (b : Bool) : π (lift (x,b)) = x := by
      change π ((x.val + if b then N else 0 : ℕ) : ZMod (2*N)) = x
      rw [map_natCast]
      cases b <;> simp
    have inject : Function.Injective lift := by
      rintro ⟨x,b⟩ ⟨y,c⟩ he
      have xy := congrArg π he
      simp only [reduce] at xy
      subst y
      have val := congrArg ZMod.val he
      simp only [lift_val] at val
      have := NeZero.pos N
      cases b <;> cases c <;> simp_all
    have sizes := Finset.card_le_card_of_injOn (s := A ×ˢ Finset.univ) (t := C)
      lift (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [reduce]; exact (Finset.mem_product.mp hp).1⟩) inject.injOn
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at sizes
    by_cases hz : (0 : ZMod (2*N)) ∈ C
    · have he := Finset.card_erase_add_one hz
      omega
    · rw [Finset.erase_eq_of_notMem hz]
      omega

theorem meng_conjecture_10_nonzero_resolution {d : ℕ} (hd : 2 ≤ d) :
    (∀ (N : ℕ) [NeZero N], d ∣ N → ∀ A : Finset (ZMod N),
      IsNonzeroMultipleFree d A → d * A.card ≤ (d-1)*N) ↔ d ≤ 4 := by
  classical
  constructor
  · intro h
    apply (meng_conjecture_10_complete_resolution hd).mp
    exact fun N _ div A free => h N div A (fun x _ => free x)
  · intro small N _ div A free
    have cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases cases with rfl | rfl | rfl
    · have subset : A ⊆ {0} := by
        intro x hx
        by_contra mis
        have ne : x ≠ 0 := fun eq => mis (by simp [eq])
        obtain ⟨k, hk, hkd, abs⟩ := free x ne
        have : k = 1 := by omega
        exact abs (by simpa [this] using hx)
      have bound := Finset.card_le_card subset
      simp only [Finset.card_singleton] at bound
      have large := Nat.le_of_dvd (NeZero.pos N) div
      omega
    · obtain ⟨B, hB, size⟩ := lift_nonzero_multiple_free (by decide) A free
      have bound := card_le_two_thirds_of_multipleFree_three B hB
      obtain ⟨m, hm⟩ := div
      omega
    · obtain ⟨B, hB, size⟩ := lift_nonzero_multiple_free (by decide) A free
      have bound := card_le_three_fourths_of_multipleFree_four B hB
      obtain ⟨m, hm⟩ := div
      omega

end MengCubeFree

#print axioms MengCubeFree.lift_nonzero_multiple_free
#print axioms MengCubeFree.meng_conjecture_10_nonzero_resolution

/-! The finite cube in the July counterexample. -/

namespace MengReplay

def generators : Fin 5 → ZMod 40 := ![1, 1, 1, 5, 8]

theorem nonempty_sums :
    (Finset.univ.filter (fun I : Finset (Fin 5) => I.Nonempty)).image
      (fun I => ∑ i ∈ I, generators i) =
      ({1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16} : Finset (ZMod 40)) := by
  decide

theorem sums_in_counterexample (I : Finset (Fin 5)) (hne : I.Nonempty) :
    (∑ i ∈ I, generators i) ∈ MengCubeFree.counterexample40 := by
  have h : ∀ J : Finset (Fin 5), J.Nonempty →
      (∑ i ∈ J, generators i) ∈ MengCubeFree.counterexample40 := by decide
  exact h I hne

theorem counterexample40_contains_cube : ¬ MengCubeFree.IsCubeFree 5 MengCubeFree.counterexample40 := by
  intro hc
  obtain ⟨I, hn, hsum⟩ := hc generators
  exact hsum (sums_in_counterexample I hn)

end MengReplay
#print axioms MengReplay.nonempty_sums
#print axioms MengReplay.counterexample40_contains_cube
