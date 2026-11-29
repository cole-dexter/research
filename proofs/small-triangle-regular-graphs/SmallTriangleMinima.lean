import SmallWitness15
import SmallWitness9_17
import SmallWitness10_23
import MinimumOrders

/-! Connected witnesses and sharp lower bounds over all nonempty finite simple graphs.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Small

/-- A connected graph attains the order, and all finite nonempty realizations have at least that order. -/
def MinimumOrder (n r c : ℕ) : Prop := by
  classical
  exact (∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj),
      G.Connected ∧ @IsTriangleRegular _ _ G dec r c) ∧
    ∀ m : ℕ, 0 < m → ∀ G : SimpleGraph (Fin m), IsTriangleRegular G r c → n ≤ m

theorem three_minimum_orders :
    MinimumOrder 15 8 17 ∧ MinimumOrder 18 9 17 ∧ MinimumOrder 18 10 23 := by
  classical
  refine ⟨⟨⟨graph15, inferInstance, graph15_connected, graph15_parameters⟩, ?_⟩,
    ⟨⟨graph9x17, inferInstance, graph9x17_connected, graph9x17_parameters⟩, ?_⟩,
    ⟨⟨graph10x23, inferInstance, graph10x23_connected, graph10x23_parameters⟩, ?_⟩⟩
  · intro m hm G reg
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa using order_8_17 G reg
  · intro m hm G reg
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa using order_9_17 G reg
  · intro m hm G reg
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa using order_10_23 G reg

end TriangleRegular.Small
