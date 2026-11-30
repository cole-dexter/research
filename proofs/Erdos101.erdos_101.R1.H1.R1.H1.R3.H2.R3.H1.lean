import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3
-- Credit: @cole-dexter
--
-- Colour coding by averaging.  Average over all colourings f of B with 12 colours.  For a fixed
-- line L, the map f -> (f corrected to be good on the 12 distinct points w L i, the old values
-- at those points) is injective, so the number of colourings is at most 12^12 times the number
-- of colourings that are good for L.  Double counting gives a colouring good for |A| / 12^12 lines.

open EuclideanGeometry

namespace OMA.StepColorCoding

lemma card_fun_le {β : Type*} [Fintype β] [DecidableEq β] (e : Fin 12 → β)
    (he : Function.Injective e) :
    Fintype.card (β → Fin 12) ≤
      12 ^ 12 * Fintype.card {f : β → Fin 12 // ∀ i, f (e i) = i} := by
  classical
  let Φ : (β → Fin 12) → {f : β → Fin 12 // ∀ i, f (e i) = i} × (Fin 12 → Fin 12) :=
    fun f => (⟨Function.extend e id f, fun i => by rw [he.extend_apply]; rfl⟩, f ∘ e)
  have hΦ : Function.Injective Φ := by
    intro f g h
    have h1 : Function.extend e id f = Function.extend e id g :=
      congrArg (fun x => (x.1 : β → Fin 12)) h
    have h2 : f ∘ e = g ∘ e := congrArg Prod.snd h
    funext b
    by_cases hb : ∃ i, e i = b
    · obtain ⟨i, rfl⟩ := hb
      exact congrFun h2 i
    · have h3 := congrFun h1 b
      rwa [Function.extend_apply' _ _ _ hb, Function.extend_apply' _ _ _ hb] at h3
  have h4 := Fintype.card_le_of_injective Φ hΦ
  rw [Fintype.card_prod] at h4
  have h5 : Fintype.card (Fin 12 → Fin 12) = 12 ^ 12 := by simp
  rw [h5, mul_comm] at h4
  exact h4

end OMA.StepColorCoding

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3.H1 := by
  classical
  intro B A w hw
  let P : (↥B → Fin 12) → AffineSubspace ℝ ℝ² → Prop :=
    fun f L => ∀ i, ∃ h : w L i ∈ B, f ⟨w L i, h⟩ = i
  have hcount : ∀ L ∈ A, Fintype.card (↥B → Fin 12) ≤
      12 ^ 12 * (Finset.univ.filter (fun f => P f L)).card := by
    intro L hL
    obtain ⟨hinj, hmem⟩ := hw L hL
    have h := OMA.StepColorCoding.card_fun_le (β := ↥B) (fun i => ⟨w L i, hmem i⟩)
      (fun i j hij => hinj (congrArg Subtype.val hij))
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    rw [Fintype.card_subtype]
    apply Finset.card_le_card
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_univ _, fun i => ⟨hmem i, hf.2 i⟩⟩
  have hdc : ∑ f : ↥B → Fin 12, (A.filter (fun L => P f L)).card =
      ∑ L ∈ A, (Finset.univ.filter (fun f => P f L)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum : ∑ _f : ↥B → Fin 12, A.card ≤
      ∑ f : ↥B → Fin 12, 12 ^ 12 * (A.filter (fun L => P f L)).card := by
    calc ∑ _f : ↥B → Fin 12, A.card = Fintype.card (↥B → Fin 12) * A.card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ _L ∈ A, Fintype.card (↥B → Fin 12) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ A, 12 ^ 12 * (Finset.univ.filter (fun f => P f L)).card :=
          Finset.sum_le_sum hcount
      _ = 12 ^ 12 * ∑ L ∈ A, (Finset.univ.filter (fun f => P f L)).card := by
          rw [Finset.mul_sum]
      _ = 12 ^ 12 * ∑ f : ↥B → Fin 12, (A.filter (fun L => P f L)).card := by rw [hdc]
      _ = ∑ f : ↥B → Fin 12, 12 ^ 12 * (A.filter (fun L => P f L)).card := by
          rw [Finset.mul_sum]
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨fun x => if h : x ∈ B then f ⟨x, h⟩ else 0,
    hf.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro L hL
  rw [Finset.mem_filter] at hL ⊢
  refine ⟨hL.1, fun i => ?_⟩
  obtain ⟨h, hv⟩ := hL.2 i
  show (if h : w L i ∈ B then f ⟨w L i, h⟩ else 0) = i
  rw [dif_pos h]
  exact hv
