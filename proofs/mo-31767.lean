import OMAStatements.S_mo_31767

namespace MO31767Aux

open OMA.S_mo_31767

/-- The finite facts checked by evaluation for a fixed n. -/
def P (n : ℕ) : Prop :=
  ∀ k ≤ n, (∀ x : Fin n → Fin 2, ∑ i, (x i : ℕ) = k → lexIdx n x < Nat.choose n k) ∧
    (∀ m < Nat.choose n k, ∃ x : Fin n → Fin 2, ∑ i, (x i : ℕ) = k ∧ lexIdx n x = m) ∧
    (Finset.univ.filter (fun x : Fin n → Fin 2 => ∑ i, (x i : ℕ) = k)).card = Nat.choose n k

instance (n : ℕ) : Decidable (P n) := by unfold P; infer_instance

theorem of_P (n : ℕ) (h : P n) (k : ℕ) (hk : k ≤ n) :
    Set.BijOn (fun x : Fin n → Fin 2 => lexIdx n x + 1)
      {x : Fin n → Fin 2 | ∑ i, (x i : ℕ) = k} (Set.Icc 1 (Nat.choose n k)) := by
  obtain ⟨hmap, hsurj, hcard⟩ := h k hk
  set S := Finset.univ.filter (fun x : Fin n → Fin 2 => ∑ i, (x i : ℕ) = k) with hS
  have hmaps : Set.MapsTo (fun x : Fin n → Fin 2 => lexIdx n x + 1)
      {x : Fin n → Fin 2 | ∑ i, (x i : ℕ) = k} (Set.Icc 1 (Nat.choose n k)) := by
    intro x hx
    have := hmap x hx
    show 1 ≤ lexIdx n x + 1 ∧ lexIdx n x + 1 ≤ Nat.choose n k
    omega
  have hsurjon : Set.SurjOn (fun x : Fin n → Fin 2 => lexIdx n x + 1)
      {x : Fin n → Fin 2 | ∑ i, (x i : ℕ) = k} (Set.Icc 1 (Nat.choose n k)) := by
    intro y hy
    obtain ⟨x, hx1, hx2⟩ := hsurj (y - 1) (by have := hy.1; have := hy.2; omega)
    exact ⟨x, hx1, by simp only; have := hy.1; omega⟩
  refine ⟨hmaps, ?_, hsurjon⟩
  have himg : S.image (fun x : Fin n → Fin 2 => lexIdx n x + 1) = Finset.Icc 1 (Nat.choose n k) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_Icc, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hmaps (show x ∈ {x : Fin n → Fin 2 | ∑ i, (x i : ℕ) = k} from hx)
      exact this
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hsurjon hy
      exact ⟨x, hx, hxy⟩
  have hc : (S.image (fun x : Fin n → Fin 2 => lexIdx n x + 1)).card = S.card := by
    rw [himg, Nat.card_Icc, hcard]; omega
  have := Finset.card_image_iff.mp hc
  intro x hx y hy hxy
  exact this (by simp [hS]; exact hx) (by simp [hS]; exact hy) hxy

set_option maxRecDepth 100000 in
theorem solve : ∀ n : ℕ, n ≤ 8 → ∀ k : ℕ, k ≤ n →
    Set.BijOn (fun x : Fin n → Fin 2 => lexIdx n x + 1)
      {x : Fin n → Fin 2 | ∑ i, (x i : ℕ) = k} (Set.Icc 1 (Nat.choose n k)) := by
  intro n hn
  apply of_P
  interval_cases n <;> decide

end MO31767Aux

open OMA.S_mo_31767 in
theorem OMA.solution : type_of% @OMA.S_mo_31767.main := MO31767Aux.solve
