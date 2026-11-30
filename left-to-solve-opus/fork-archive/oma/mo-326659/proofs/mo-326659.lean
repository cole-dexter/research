import OMAStatements.S_mo_326659

namespace OMA.P_mo_326659

theorem hall (a : ℕ) (D : Finset (Fin 12))
    (hc : (Finset.univ.filter (fun i : Fin 12 => ∃ d ∈ D, ((d : ℕ) + 1) ∣ a + (i : ℕ))).card < D.card) :
    ¬ ∃ σ : Fin 12 → Fin 12, Function.Bijective σ ∧ ∀ i : Fin 12, ((σ i : ℕ) + 1) ∣ a + (i : ℕ) := by
  rintro ⟨σ, hb, hσ⟩
  obtain ⟨τ, hτ⟩ := hb.2.hasRightInverse
  have hinj : Set.InjOn τ D := fun x _ y _ h => by rw [← hτ x, ← hτ y, h]
  have hmap : Set.MapsTo τ D (Finset.univ.filter (fun i : Fin 12 => ∃ d ∈ D, ((d : ℕ) + 1) ∣ a + (i : ℕ))) := by
    intro d hd
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨d, hd, by have := hσ (τ d); rwa [hτ d] at this⟩
  have := Finset.card_le_card_of_injOn τ hmap hinj
  omega

end OMA.P_mo_326659

open OMA.S_mo_326659 in
theorem OMA.solution : type_of% @OMA.S_mo_326659.main := by
  refine ⟨⟨by norm_num, ![9, 2, 7, 0, 5, 4, 3, 8, 1, 6, 11, 10], by decide, by decide⟩, ?_⟩
  rintro a ⟨ha, h⟩
  by_contra hlt
  push_neg at hlt
  interval_cases a
  · exact OMA.P_mo_326659.hall 13 {5, 8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 14 {5, 8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 15 {5, 8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 16 {3, 7, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 17 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 18 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 19 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 20 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 21 {5, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 22 {5, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 23 {5, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 24 {5, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 25 {5, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 26 {5, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 27 {5, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 28 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 29 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 30 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 31 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 32 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 33 {7, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 34 {7, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 35 {7, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 36 {7, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 37 {4, 8, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 38 {4, 8, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 39 {3, 7, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 40 {3, 7, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 41 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 42 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 43 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 44 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 45 {4, 5, 8, 9, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 46 {4, 9, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 47 {4, 9, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 48 {4, 9, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 49 {5, 8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 50 {6, 7} (by decide) h
  · exact OMA.P_mo_326659.hall 51 {6, 7} (by decide) h
  · exact OMA.P_mo_326659.hall 52 {9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 53 {9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 54 {9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 55 {9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 56 {9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 57 {6, 8} (by decide) h
  · exact OMA.P_mo_326659.hall 58 {6, 8} (by decide) h
  · exact OMA.P_mo_326659.hall 59 {5, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 60 {5, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 61 {5, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 62 {5, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 63 {5, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 64 {6, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 65 {6, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 66 {7, 8} (by decide) h
  · exact OMA.P_mo_326659.hall 67 {7, 8} (by decide) h
  · exact OMA.P_mo_326659.hall 68 {7, 8} (by decide) h
  · exact OMA.P_mo_326659.hall 69 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 70 {6, 7, 9, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 71 {6, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 72 {6, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 73 {7, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 74 {7, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 75 {7, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 76 {7, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 77 {3, 7, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 78 {6, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 79 {6, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 80 {3, 7, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 81 {7, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 82 {7, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 83 {7, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 84 {7, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 85 {8, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 86 {8, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 87 {8, 9} (by decide) h
  · exact OMA.P_mo_326659.hall 88 {5, 9, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 89 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 90 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 91 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 92 {7, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 93 {8, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 94 {8, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 95 {8, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 96 {8, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 97 {8, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 98 {8, 10, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 99 {2, 5, 6, 8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 100 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 101 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 102 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 103 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 104 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 105 {8, 11} (by decide) h
  · exact OMA.P_mo_326659.hall 106 {6, 7} (by decide) h
  · exact OMA.P_mo_326659.hall 107 {6, 7} (by decide) h
  · exact OMA.P_mo_326659.hall 108 {9, 10} (by decide) h
  · exact OMA.P_mo_326659.hall 109 {9, 10, 11} (by decide) h
