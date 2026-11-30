import OMAStatements.S_oeis_a308649

namespace OMA.A308649Proof

open OMA.S_oeis_a308649

/-- Offsets of the six consecutive primes 1601, 1607, 1609, 1613, 1619, 1621. -/
def O : List ℕ := [0, 6, 8, 12, 18, 20]

def off (i : Fin 6) : ℕ := O.getD i.val 0

/-- A small prime factor of 1601 + s for the composite values in between. -/
def w : List ℕ := [0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0]

theorem table : ∀ s < 21, s ∉ O →
    w.getD s 0 ∣ 210 ∧ w.getD s 0 ∣ 1601 + s ∧ 1 < w.getD s 0 ∧ w.getD s 0 < 1601 := by
  decide

theorem off_prime : ∀ i : Fin 6, (1601 + off i).Prime := by
  intro i; fin_cases i <;> norm_num [off, O]

theorem off_mem : ∀ i : Fin 6, off i ∈ O := by
  intro i; fin_cases i <;> decide

theorem mem_off : ∀ s, s ∈ O → ∃ i : Fin 6, off i = s := by
  intro s hs
  simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

theorem admissible (q : ℕ) (hq : q.Prime) :
    ∃ m : ℤ, ¬ (q : ℤ) ∣ ∏ i : Fin 6, ((210 : ℤ) * m + ((1601 + off i : ℕ) : ℤ)) := by
  have hqi : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  by_cases hsmall : q ∣ 210
  · refine ⟨0, fun h => ?_⟩
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hqi _).mp h
    simp only [mul_zero, zero_add] at hi
    have h1 : q ∣ 1601 + off i := Int.natCast_dvd_natCast.mp hi
    have h2 := (Nat.prime_dvd_prime_iff_eq hq (off_prime i)).mp h1
    have h3 : q ≤ 210 := Nat.le_of_dvd (by norm_num) hsmall
    omega
  · by_contra hcon
    push_neg at hcon
    have hq7 : 7 < q := by
      by_contra h
      push_neg at h
      interval_cases q <;> revert hq hsmall <;> decide
    have hpick : ∀ m : Fin 7, ∃ i : Fin 6,
        (q : ℤ) ∣ (210 : ℤ) * (m : ℕ) + ((1601 + off i : ℕ) : ℤ) := by
      intro m
      exact (Prime.dvd_finsetProd_iff hqi _).mp (hcon ((m : ℕ) : ℤ)) |>.imp fun i h => h.2
    choose f hf using hpick
    obtain ⟨m1, m2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have h1 := hf m1
    have h2 := hf m2
    rw [heq] at h1
    have hd : (q : ℤ) ∣ 210 * (((m1 : ℕ) : ℤ) - ((m2 : ℕ) : ℤ)) := by
      have := dvd_sub h1 h2
      have e : (210 : ℤ) * ((m1 : ℕ) : ℤ) + ((1601 + off (f m2) : ℕ) : ℤ) -
          ((210 : ℤ) * ((m2 : ℕ) : ℤ) + ((1601 + off (f m2) : ℕ) : ℤ)) =
          210 * (((m1 : ℕ) : ℤ) - ((m2 : ℕ) : ℤ)) := by ring
      rwa [e] at this
    rcases (Prime.dvd_mul hqi).mp hd with h | h
    · exact hsmall (Int.natCast_dvd_natCast.mp (by exact_mod_cast h))
    · have hm1 := m1.isLt
      have hm2 := m2.isLt
      have hne' : (m1 : ℕ) ≠ (m2 : ℕ) := fun e => hne (Fin.ext e)
      obtain ⟨t, ht⟩ := h
      have : (q : ℤ) * |t| ≤ 6 := by
        have : |((m1 : ℕ) : ℤ) - ((m2 : ℕ) : ℤ)| ≤ 6 := by
          rw [abs_le]; constructor <;> omega
        rw [ht, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)] at this
        exact this
      have ht0 : t ≠ 0 := by
        rintro rfl; simp at ht; omega
      have : 1 ≤ |t| := Int.one_le_abs ht0
      nlinarith

theorem count_congr' (p r : ℕ → Prop) [DecidablePred p] [DecidablePred r] (t : ℕ)
    (h : ∀ s < t, p s ↔ r s) : Nat.count p t = Nat.count r t := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro s hs
  exact h s (Finset.mem_range.mp hs)

theorem key (A : ℕ) (hO : ∀ s, s ≤ 20 → ((A + s).Prime ↔ s ∈ O)) (j : Fin 6) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime A + j.val) = A + off j := by
  have hp : (A + off j).Prime := (hO _ (by fin_cases j <;> decide)).mpr (off_mem j)
  have hc : Nat.count Nat.Prime (A + off j) = Nat.count Nat.Prime A + j.val := by
    rw [Nat.count_add]
    congr 1
    rw [count_congr' (fun s => (A + s).Prime) (fun s => s ∈ O) (off j)
      (fun s hs => hO s (by fin_cases j <;> simp [off, O] at hs ⊢ <;> omega))]
    fin_cases j <;> decide
  rw [← hc, Nat.nth_count hp]

end OMA.A308649Proof

open OMA.S_oeis_a308649 OMA.A308649Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a308649.main := by
  intro hD
  have hinf := hD 6 (fun _ => 210) (fun i => ((1601 + off i : ℕ) : ℤ)) (fun _ => by norm_num)
    (fun q hq => admissible q hq)
  have hmem : ∀ m ∈ {m : ℕ | ∀ i : Fin 6, 0 < (210 : ℤ) * m + ((1601 + off i : ℕ) : ℤ) ∧
      ((210 : ℤ) * m + ((1601 + off i : ℕ) : ℤ)).natAbs.Prime},
      210 * m + 1601 ∈ terms := by
    intro m hm
    have hO : ∀ s, s ≤ 20 → ((210 * m + 1601 + s).Prime ↔ s ∈ O) := by
      intro s hs
      constructor
      · intro hp
        by_contra hsO
        obtain ⟨h1, h2, h3, h4⟩ := table s (by omega) hsO
        have hdvd : w.getD s 0 ∣ 210 * m + 1601 + s := by
          rw [add_assoc]; exact dvd_add (dvd_mul_of_dvd_left h1 m) h2
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
      · intro hsO
        obtain ⟨i, rfl⟩ := mem_off s hsO
        have := (hm i).2
        have e : (210 : ℤ) * m + ((1601 + off i : ℕ) : ℤ) = ((210 * m + 1601 + off i : ℕ) : ℤ) := by
          push_cast; ring
        rwa [e, Int.natAbs_natCast] at this
    set k := Nat.count Nat.Prime (210 * m + 1601)
    have hk : ∀ j : Fin 6, Nat.nth Nat.Prime (k + j.val) = 210 * m + 1601 + off j :=
      key _ hO
    refine ⟨k, by have := (hk 0).symm; simpa [off, O] using this, ?_⟩
    have e0 := hk 0
    have e1 := hk 1
    have e2 := hk 2
    have e3 := hk 3
    have e4 := hk 4
    have e5 := hk 5
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at e0 e1 e2
    have e3' : Nat.nth Nat.Prime (k + 3) = 210 * m + 1601 + 12 := e3
    have e4' : Nat.nth Nat.Prime (k + 4) = 210 * m + 1601 + 18 := e4
    have e5' : Nat.nth Nat.Prime (k + 5) = 210 * m + 1601 + 20 := e5
    have e1' : Nat.nth Nat.Prime (k + 1) = 210 * m + 1601 + 6 := e1
    have e2' : Nat.nth Nat.Prime (k + 2) = 210 * m + 1601 + 8 := e2
    have e0' : Nat.nth Nat.Prime k = 210 * m + 1601 + 0 := e0
    have hdet : det k = 4 := by
      unfold det P
      rw [e0', e1', e2', e3', e4', e5']
      push_cast; ring
    rw [hdet]; norm_num
  have hinj : Function.Injective (fun m : ℕ => 210 * m + 1601) := by
    intro a b h; simp only at h; omega
  exact (hinf.image hinj.injOn).mono (by rintro _ ⟨m, hm, rfl⟩; exact hmem m hm)

-- The statement statements/oeis-a308649.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).

-- Re-checked against the proof now on main (tools/prooflen.py: shorter, 4211 against 4438).
