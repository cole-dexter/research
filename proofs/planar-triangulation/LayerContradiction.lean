/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import LayerInduction

namespace PlanarLayers

private theorem list_cost_floor (L : List (ℤ × ℤ)) (a : ℤ)
    (lower : ∀ c ∈ L, a ≤ c.2) : (L.length : ℤ)*a ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have hc := lower c (List.mem_cons_self ..)
    have hL := ih (fun x hx => lower x (List.mem_cons_of_mem c hx))
    simp only [List.length_cons, Nat.cast_add_one, List.map_cons, List.sum_cons]
    linarith

/-- A peak cannot cost more than all remaining layers combined when the
three-or-more positive tail costs bound both the total drop and the layer sizes. -/
theorem large_peak_impossible (h S : ℤ) (L : List (ℤ × ℤ))
    (len : 3 ≤ L.length) (mass : (L.map Prod.snd).sum = S)
    (positive : ∀ c ∈ L, 1 ≤ c.2)
    (tri : ∀ c ∈ L, 2*c.1 ≤ c.2*(c.2-1))
    (drop : ∀ c ∈ L, h ≤ c.1+S) (too_large : S*(S-1) < 2*h) : False := by
  have hlen : (3 : ℤ) ≤ L.length := by exact_mod_cast len
  have base := list_cost_floor L 1 positive
  rw [mass, mul_one] at base
  have hs : 3 ≤ S := hlen.trans base
  have floors : ∀ c ∈ L, S-1 ≤ c.2 := by
    intro c hc
    apply le_trans (show S-1 ≤ S+1-2 by omega)
    apply remaining_cost_lower (S+1) h c.1 c.2 (by omega) (by linarith [positive c hc])
    · ring_nf at too_large ⊢
      exact too_large
    · linarith [drop c hc]
    · exact tri c hc
  have higher := list_cost_floor L (S-1) floors
  rw [mass] at higher
  nlinarith [mul_nonneg (sub_nonneg.mpr hlen) (show 0 ≤ S-1 by omega)]

end PlanarLayers
