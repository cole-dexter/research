import OMAStatements.S_mo_311217

open Finset

namespace OMA.Aux311217

theorem cheb (s : Finset ℕ) (w u v : ℕ → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (h : ∀ a ∈ s, ∀ b ∈ s, 0 < w a → 0 < w b → a ≤ b → u a ≤ u b ∧ v b ≤ v a) :
    (∑ a ∈ s, w a) * (∑ a ∈ s, w a * u a * v a) ≤
      (∑ a ∈ s, w a * u a) * (∑ a ∈ s, w a * v a) := by
  have key : ∑ a ∈ s, ∑ b ∈ s, w a * w b * ((u a - u b) * (v b - v a)) =
      2 * ((∑ a ∈ s, w a * u a) * (∑ a ∈ s, w a * v a)) -
        2 * ((∑ a ∈ s, w a) * (∑ a ∈ s, w a * u a * v a)) := by
    have e1 : ∀ a b, w a * w b * ((u a - u b) * (v b - v a)) =
        (w a * u a) * (w b * v b) + (w b * u b) * (w a * v a)
          - w a * (w b * u b * v b) - w b * (w a * u a * v a) := by
      intro a b; ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => (w b * u b) * (w a * v a)),
      Finset.sum_comm (f := fun a b => w b * (w a * u a * v a))]
    simp only [← Finset.sum_mul_sum]
    ring
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, w a * w b * ((u a - u b) * (v b - v a)) := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    rcases (hw a ha).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    rcases (hw b hb).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    apply mul_nonneg (mul_nonneg h0.le h1.le)
    rcases le_total a b with hab | hab
    · obtain ⟨h2, h3⟩ := h a ha b hb h0 h1 hab
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · obtain ⟨h2, h3⟩ := h b hb a ha h1 h0 hab
      exact mul_nonneg (by linarith) (by linarith)
  linarith

variable {α : Type*} [DecidableEq α]

theorem level_step (D : Finset α) (h : Finset α → ℝ) (hm : Monotone h) (j : ℕ) :
    ((D.card - j : ℕ) : ℝ) * (∑ X ∈ powersetCard j D, h X) ≤
      ((j + 1 : ℕ) : ℝ) * (∑ Y ∈ powersetCard (j + 1) D, h Y) := by
  have e1 : ((D.card - j : ℕ) : ℝ) * (∑ X ∈ powersetCard j D, h X) =
      ∑ X ∈ powersetCard j D, ∑ y ∈ D \ X, h X := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X hX
    rw [mem_powersetCard] at hX
    rw [Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset hX.1, hX.2]
  have e2 : ((j + 1 : ℕ) : ℝ) * (∑ Y ∈ powersetCard (j + 1) D, h Y) =
      ∑ Y ∈ powersetCard (j + 1) D, ∑ y ∈ Y, h Y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [mem_powersetCard] at hY
    rw [Finset.sum_const, nsmul_eq_mul, hY.2]
  rw [e1, e2]
  calc ∑ X ∈ powersetCard j D, ∑ y ∈ D \ X, h X
      ≤ ∑ X ∈ powersetCard j D, ∑ y ∈ D \ X, h (insert y X) := by
        apply Finset.sum_le_sum; intro X _; apply Finset.sum_le_sum; intro y _
        exact hm (Finset.subset_insert y X)
    _ = ∑ Y ∈ powersetCard (j + 1) D, ∑ y ∈ Y, h Y := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨X, y⟩ hx
          simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hx ⊢
          refine ⟨⟨insert_subset hx.2.1 hx.1.1, ?_⟩, mem_insert_self _ _⟩
          rw [card_insert_of_notMem hx.2.2, hx.1.2]
        · rintro ⟨Y, y⟩ hx
          simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hx ⊢
          refine ⟨⟨(erase_subset _ _).trans hx.1.1, ?_⟩, hx.1.1 hx.2, notMem_erase _ _⟩
          rw [card_erase_of_mem hx.2, hx.1.2]; rfl
        · rintro ⟨X, y⟩ hx
          simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hx
          simp [erase_insert hx.2.2]
        · rintro ⟨Y, y⟩ hx
          simp only [mem_sigma, mem_powersetCard] at hx
          simp [insert_erase hx.2]
        · rintro ⟨X, y⟩ _; rfl

noncomputable def avg (D : Finset α) (h : Finset α → ℝ) (j : ℕ) : ℝ :=
  (∑ X ∈ powersetCard j D, h X) / (D.card.choose j : ℝ)

theorem avg_succ (D : Finset α) (h : Finset α → ℝ) (hm : Monotone h) (j : ℕ)
    (hj : j < D.card) : avg D h j ≤ avg D h (j + 1) := by
  unfold avg
  have hc1 : (0 : ℝ) < D.card.choose j := by exact_mod_cast Nat.choose_pos hj.le
  have hc2 : (0 : ℝ) < D.card.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
  rw [div_le_div_iff₀ hc1 hc2]
  have hrel : ((D.card.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (D.card.choose j : ℝ) * ((D.card - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq D.card j
  have hs := level_step D h hm j
  have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hc1' : (0 : ℝ) ≤ D.card.choose j := hc1.le
  refine le_of_mul_le_mul_right ?_ hj1
  calc (∑ X ∈ powersetCard j D, h X) * ((D.card.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)
      = (D.card.choose j : ℝ) * (((D.card - j : ℕ) : ℝ) * (∑ X ∈ powersetCard j D, h X)) := by
        rw [mul_assoc, hrel]; ring
    _ ≤ (D.card.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) * (∑ Y ∈ powersetCard (j + 1) D, h Y)) :=
        mul_le_mul_of_nonneg_left hs hc1'
    _ = _ := by ring

theorem avg_mono (D : Finset α) (h : Finset α → ℝ) (hm : Monotone h) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ D.card) : avg D h j ≤ avg D h k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (ih (by omega)).trans (avg_succ D h hm k (by omega))


variable [Fintype α]

theorem decomp (A : Finset α) (m : ℕ) (Φ : Finset α → Finset α → ℝ) :
    ∑ S ∈ powersetCard m (univ : Finset α), Φ (S ∩ A) (S \ A) =
      ∑ a ∈ range (m + 1), ∑ X ∈ powersetCard a A, ∑ Y ∈ powersetCard (m - a) Aᶜ, Φ X Y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S ∩ A).card) (t := range (m + 1))]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    rw [← Finset.sum_product']
    refine Finset.sum_bij' (fun S _ => (S ∩ A, S \ A)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS
      simp only [mem_product, mem_powersetCard]
      have := card_sdiff_add_card_inter S A
      refine ⟨⟨inter_subset_right, hS.2⟩, ?_, ?_⟩
      · intro x hx; simp only [mem_sdiff] at hx; simpa using hx.2
      · omega
    · rintro ⟨X, Y⟩ hp
      simp only [mem_product, mem_powersetCard] at hp
      obtain ⟨⟨hXA, hXc⟩, hYA, hYc⟩ := hp
      have hdisj : Disjoint X Y := by
        rw [Finset.disjoint_left]
        intro x hx hy
        have := hYA hy
        simp only [mem_compl] at this
        exact this (hXA hx)
      have hint : (X ∪ Y) ∩ A = X := by
        ext x; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxA⟩
          · exact hx
          · have := hYA hx; simp only [mem_compl] at this; exact absurd hxA this
        · intro hx; exact ⟨Or.inl hx, hXA hx⟩
      simp only [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hdisj, hXc, hYc]; omega
      · rw [hint, hXc]
    · intro S _
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · rintro ⟨X, Y⟩ hp
      simp only [mem_product, mem_powersetCard] at hp
      obtain ⟨⟨hXA, hXc⟩, hYA, hYc⟩ := hp
      have hYA' : ∀ x ∈ Y, x ∉ A := fun x hx => by simpa using hYA hx
      simp only [Prod.mk.injEq]
      constructor
      · ext x; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxA⟩
          · exact hx
          · exact absurd hxA (hYA' x hx)
        · intro hx; exact ⟨Or.inl hx, hXA hx⟩
      · ext x; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hx | hx, hxA⟩
          · exact absurd (hXA hx) hxA
          · exact hx
        · intro hx; exact ⟨Or.inr hx, hYA' x hx⟩
    · intro S _; rfl
  · intro S hS
    simp only [mem_powersetCard] at hS
    rw [mem_range]
    have := card_le_card (inter_subset_left (s₁ := S) (s₂ := A))
    omega

theorem core (m : ℕ) (A B : Finset α) (hAB : Disjoint A B) (f g : Finset α → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    ((Fintype.card α).choose m : ℝ) * (∑ S ∈ powersetCard m (univ : Finset α), f (S ∩ A) * g (S ∩ B)) ≤
      (∑ S ∈ powersetCard m (univ : Finset α), f (S ∩ A)) *
        (∑ S ∈ powersetCard m (univ : Finset α), g (S ∩ B)) := by
  have hSB : ∀ S : Finset α, S ∩ B = (S \ A) ∩ B := by
    intro S; ext x; simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.disjoint_right.mp hAB h2⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  have hg' : Monotone (fun Y : Finset α => g (Y ∩ B)) := by
    intro X Y hXY; exact hg (Finset.inter_subset_inter hXY le_rfl)
  let u : ℕ → ℝ := fun a => avg A f a
  let v : ℕ → ℝ := fun a => avg Aᶜ (fun Y => g (Y ∩ B)) (m - a)
  let w : ℕ → ℝ := fun a => (A.card.choose a : ℝ) * (Aᶜ.card.choose (m - a) : ℝ)
  have hFA : ∀ a, ∑ X ∈ powersetCard a A, f X = (A.card.choose a : ℝ) * u a := by
    intro a
    by_cases h : A.card.choose a = 0
    · have hlt : A.card < a := by
        by_contra hc; exact (Nat.choose_pos (by omega)).ne' h
      rw [h, powersetCard_eq_empty.mpr hlt]; simp
    · simp only [u, avg]; field_simp
  have hGA : ∀ a, ∑ Y ∈ powersetCard (m - a) Aᶜ, g (Y ∩ B) = (Aᶜ.card.choose (m - a) : ℝ) * v a := by
    intro a
    by_cases h : Aᶜ.card.choose (m - a) = 0
    · have hlt : Aᶜ.card < m - a := by
        by_contra hc; exact (Nat.choose_pos (by omega)).ne' h
      rw [h, powersetCard_eq_empty.mpr hlt]; simp
    · simp only [v, avg]; field_simp
  have E1 : ∑ S ∈ powersetCard m (univ : Finset α), f (S ∩ A) * g (S ∩ B) =
      ∑ a ∈ range (m + 1), w a * u a * v a := by
    rw [Finset.sum_congr rfl (fun S _ => by rw [hSB S]), decomp A m (fun X Y => f X * g (Y ∩ B))]
    apply sum_congr rfl; intro a _
    rw [← Finset.sum_mul_sum, hFA, hGA]; simp only [w]; ring
  have E2 : ∑ S ∈ powersetCard m (univ : Finset α), f (S ∩ A) =
      ∑ a ∈ range (m + 1), w a * u a := by
    rw [decomp A m (fun X _ => f X)]
    apply sum_congr rfl; intro a _
    simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    rw [← Finset.mul_sum, hFA]; simp only [w]; ring
  have E3 : ∑ S ∈ powersetCard m (univ : Finset α), g (S ∩ B) =
      ∑ a ∈ range (m + 1), w a * v a := by
    rw [Finset.sum_congr rfl (fun S _ => by rw [hSB S]), decomp A m (fun _ Y => g (Y ∩ B))]
    apply sum_congr rfl; intro a _
    simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    rw [hGA]; simp only [w]; ring
  have E4 : ((Fintype.card α).choose m : ℝ) = ∑ a ∈ range (m + 1), w a := by
    have := decomp A m (fun _ _ => (1 : ℝ))
    simp only [sum_const, card_powersetCard, nsmul_eq_mul, mul_one, card_univ] at this
    rw [this]
  rw [E1, E2, E3, E4]
  apply cheb
  · intro a _; simp only [w]; positivity
  · intro a _ b _ ha hb hab
    have ha1 : a ≤ A.card := by
      by_contra hc
      simp only [w, Nat.choose_eq_zero_of_lt (by omega : A.card < a)] at ha; simp at ha
    have hb1 : b ≤ A.card := by
      by_contra hc
      simp only [w, Nat.choose_eq_zero_of_lt (by omega : A.card < b)] at hb; simp at hb
    have ha2 : m - a ≤ Aᶜ.card := by
      by_contra hc
      simp only [w, Nat.choose_eq_zero_of_lt (by omega : Aᶜ.card < m - a)] at ha; simp at ha
    exact ⟨avg_mono A f hf hab hb1, avg_mono Aᶜ _ hg' (by omega) ha2⟩

end OMA.Aux311217

namespace OMA.Aux311217b

open Finset OMA.S_mo_311217

theorem card_ss (n m : ℕ) (hm : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    (successSet m σ).card = m := by
  have : successSet m σ = (univ.filter fun j : Fin n => (j : ℕ) < m).map σ.symm.toEmbedding := by
    ext i; simp [successSet, Finset.mem_map_equiv]
  rw [this, card_map, Fin.card_filter_val_lt, min_eq_right hm]

theorem fiber_card (n m : ℕ) (hm : m ≤ n) (S : Finset (Fin n)) (hS : S.card = m) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => successSet m σ = S).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => successSet m σ = successSet m 1).card := by
  have hcard : Fintype.card {x // x ∈ S} = Fintype.card {x : Fin n // (x : ℕ) < m} := by
    rw [Fintype.card_coe, Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hm, hS]
  let e : {x // x ∈ S} ≃ {x : Fin n // (x : ℕ) < m} := Fintype.equivOfCardEq hcard
  let ρ : Equiv.Perm (Fin n) := e.extendSubtype
  have hρ : ∀ x, x ∈ S ↔ ((ρ x : Fin n) : ℕ) < m := by
    intro x
    constructor
    · intro hx; exact Equiv.extendSubtype_mem e x hx
    · intro h; by_contra hx; exact Equiv.extendSubtype_not_mem e x hx h
  have hI : ∀ i : Fin n, i ∈ successSet m (1 : Equiv.Perm (Fin n)) ↔ (i : ℕ) < m := by
    intro i; unfold successSet; rw [Finset.mem_filter]; simp
  refine Finset.card_bij' (fun σ _ => σ * ρ⁻¹) (fun σ _ => σ * ρ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    ext i
    rw [hI]
    have := Finset.ext_iff.mp hσ (ρ⁻¹ i)
    simp only [successSet, mem_filter, mem_univ, true_and] at this ⊢
    rw [Equiv.Perm.mul_apply, this, hρ]
    simp
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    ext i
    rw [hρ]
    have := Finset.ext_iff.mp hσ (ρ i)
    rw [hI] at this
    simp only [successSet, mem_filter, mem_univ, true_and] at this ⊢
    rw [Equiv.Perm.mul_apply, this]
  · intro σ _; simp
  · intro σ _; simp

theorem perm_reindex (n m : ℕ) (hm : m ≤ n) : ∃ c : ℕ,
    Fintype.card (Equiv.Perm (Fin n)) = c * n.choose m ∧
    ∀ φ : Finset (Fin n) → ℝ, ∑ σ : Equiv.Perm (Fin n), φ (successSet m σ) =
      (c : ℝ) * ∑ S ∈ powersetCard m (univ : Finset (Fin n)), φ S := by
  refine ⟨(univ.filter fun σ : Equiv.Perm (Fin n) => successSet m σ = successSet m 1).card, ?_, ?_⟩
  · have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))),
        successSet m σ ∈ powersetCard m (univ : Finset (Fin n)) := by
      intro σ _; rw [mem_powersetCard]; exact ⟨subset_univ _, card_ss n m hm σ⟩
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_congr rfl (fun S hS => fiber_card n m hm S (mem_powersetCard.mp hS).2)]
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · intro φ
    have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))),
        successSet m σ ∈ powersetCard m (univ : Finset (Fin n)) := by
      intro σ _; rw [mem_powersetCard]; exact ⟨subset_univ _, card_ss n m hm σ⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(mem_filter.mp hσ).2]), sum_const,
      fiber_card n m hm S (mem_powersetCard.mp hS).2, nsmul_eq_mul]

end OMA.Aux311217b


open OMA.S_mo_311217 in
theorem OMA.solution : type_of% @OMA.S_mo_311217.main := by
  intro n k m _ hm A B _ hAB f g hf hg
  obtain ⟨c, hc, hsum⟩ := OMA.Aux311217b.perm_reindex n m hm
  rw [hsum (fun S => f (S ∩ A) * g (S ∩ B)), hsum (fun S => f (S ∩ A)),
    hsum (fun S => g (S ∩ B)), hc]
  have hcore := OMA.Aux311217.core m A B hAB f g hf hg
  rw [Fintype.card_fin] at hcore
  have hc0 : (0 : ℝ) ≤ (c : ℝ) * c := by positivity
  push_cast
  calc (c : ℝ) * (n.choose m : ℝ) * ((c : ℝ) * ∑ S ∈ Finset.powersetCard m Finset.univ,
          f (S ∩ A) * g (S ∩ B))
      = ((c : ℝ) * c) * ((n.choose m : ℝ) * ∑ S ∈ Finset.powersetCard m Finset.univ,
          f (S ∩ A) * g (S ∩ B)) := by ring
    _ ≤ ((c : ℝ) * c) * ((∑ S ∈ Finset.powersetCard m Finset.univ, f (S ∩ A)) *
          (∑ S ∈ Finset.powersetCard m Finset.univ, g (S ∩ B))) :=
        mul_le_mul_of_nonneg_left hcore hc0
    _ = _ := by ring
