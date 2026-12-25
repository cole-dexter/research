import Mathlib

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

namespace MonskyThirteen

variable {K : Type*} [Field K]

def label (u : K) : K := -(u + u⁻¹)

private lemma pair_exists (s : Multiset K) (h : s ≠ 0)
    (hinv : s.map Inv.inv = s) (h7 : ∀ u ∈ s, u ^ 7 = 1)
    (heven : Even s.card) :
    ∃ u t, s = u ::ₘ u⁻¹ ::ₘ t := by
  by_cases hex : ∃ u ∈ s, u⁻¹ ≠ u
  · obtain ⟨u, hu, hne⟩ := hex
    have hv : u⁻¹ ∈ s := by
      rw [← hinv]
      exact Multiset.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hu
    have hvt := (Multiset.mem_cons.mp hv).resolve_left hne
    obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hvt
    exact ⟨u, w, rfl⟩
  push Not at hex
  have hall (u : K) (hu : u ∈ s) : u = 1 := by
    have hu7 := h7 u hu
    have hu0 : u ≠ 0 := by
      intro hz
      simp [hz] at hu7
    have hsq : u ^ 2 = 1 := by
      rw [sq, ← hex u hu]
      simpa [hex u hu] using mul_inv_cancel₀ hu0
    rw [show 7 = 2 * 3 + 1 by decide, pow_succ, pow_mul, hsq, one_pow, one_mul] at hu7
    exact hu7
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hu
  have ht : t ≠ 0 := by
    intro hz
    obtain ⟨m, hm⟩ := heven
    simp [hz] at hm
    omega
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero ht
  have hvu : v = u⁻¹ := by
    rw [hex u hu, hall u hu, hall v (Multiset.mem_cons.mpr (.inr hv))]
  obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hv
  exact ⟨u, w, by rw [hw, hvu]⟩

variable [CharP K 13]

lemma label_cases (u : K) (h : u ^ 7 = 1) :
    label u = 3 ∨ label u = 5 ∨ label u = 6 ∨ label u = -2 := by
  have h13 : (13 : K) = 0 := by simpa using CharP.cast_eq_zero K 13
  have hu : u ≠ 0 := by
    intro hz
    simp [hz] at h
  have aux (c : K) (e : u ^ 2 + c * u + 1 = 0) : label u = c := by
    unfold label
    apply mul_right_cancel₀ hu
    rw [neg_mul, add_mul, inv_mul_cancel₀ hu]
    linear_combination -e
  have hz :
      (u - 1) * (u ^ 2 + 3 * u + 1) * (u ^ 2 + 5 * u + 1) *
        (u ^ 2 + 6 * u + 1) = 0 := by
    linear_combination h + (u^6 + 4*u^5 + 4*u^4 - 4*u^3 - 4*u^2 - u) * h13
  simp only [mul_eq_zero] at hz
  rcases hz with ((h1 | h3) | h5) | h6
  · right; right; right
    rw [sub_eq_zero.mp h1, label, inv_one]
    ring
  · exact .inl (aux 3 h3)
  · exact .inr (.inl (aux 5 h5))
  · exact .inr (.inr (.inl (aux 6 h6)))

private lemma distinct :
    (3:K) ≠ 5 ∧ (3:K) ≠ 6 ∧ (3:K) ≠ -2 ∧
      (5:K) ≠ 6 ∧ (5:K) ≠ -2 ∧ (6:K) ≠ -2 := by
  have eqs :
      (3:ZMod 13) ≠ 5 ∧ (3:ZMod 13) ≠ 6 ∧ (3:ZMod 13) ≠ -2 ∧
      (5:ZMod 13) ≠ 6 ∧ (5:ZMod 13) ≠ -2 ∧ (6:ZMod 13) ≠ -2 := by decide
  have f := ZMod.castHom_injective (n := 13) K
  simp only [Ne, ← f.eq_iff] at eqs
  simpa only [map_ofNat, map_neg] using eqs


variable {R : Type*} [CommRing R]

def quad (x y c : R) : R := x^2 + c*x*y + y^2

omit [CharP K 13] in
private lemma pair_prod (u : K) (hu : u ≠ 0) (φ : K →+* R) (x y : R) :
    (x - φ u * y) * (x - φ u⁻¹ * y) = quad x y (φ (label u)) := by
  have h : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  rw [quad, label, map_neg, map_add]
  linear_combination y ^ 2 * h

variable [DecidableEq K]

/-- Pair inverse roots after dividing by the Legendre sign.
The identity holds for arbitrary images in a commutative ring, including
the two indeterminates of a polynomial ring. -/
theorem factorization (s : Multiset K) (hinv : s.map Inv.inv = s)
    (h7 : ∀ u ∈ s, u ^ 7 = 1) (heven : Even s.card) (φ : K →+* R) :
    ∃ a b c d : ℕ, s.card = 2 * (a + b + c + d) ∧
      s.countP (fun u => label u = 3) = 2 * a ∧
      s.countP (fun u => label u = 5) = 2 * b ∧
      s.countP (fun u => label u = 6) = 2 * c ∧
      s.countP (fun u => label u = -2) = 2 * d ∧
      ∀ x y : R, (s.map (fun u => x - φ u * y)).prod =
        quad x y 3 ^ a * quad x y 5 ^ b * quad x y 6 ^ c * quad x y (-2) ^ d := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases h : s = 0
    · exact ⟨0, 0, 0, 0, by simp [h]⟩
    obtain ⟨u, t, rfl⟩ := pair_exists s h hinv h7 heven
    have hu7 := h7 u (by simp)
    have hu : u ≠ 0 := by
      intro e
      simp [e] at hu7
    have htinv : t.map Inv.inv = t := by
      rw [Multiset.map_cons, Multiset.map_cons, inv_inv, Multiset.cons_swap u⁻¹ u,
        Multiset.cons_inj_right, Multiset.cons_inj_right] at hinv
      exact hinv
    have ht7 (w : K) (hw : w ∈ t) := h7 w (by simp [hw])
    have hte : Even t.card := by
      obtain ⟨m, hm⟩ := heven
      simp only [Multiset.card_cons] at hm
      exact ⟨m - 1, by omega⟩
    obtain ⟨a,b,c,d,hn,ha,hb,hc,hd,hp⟩ := ih t
      (lt_trans (Multiset.lt_cons_self t u⁻¹) (Multiset.lt_cons_self _ u)) htinv ht7 hte
    obtain ⟨n35,n36,n32,n56,n52,n62⟩ := distinct (K := K)
    have hl : label u⁻¹ = label u := by rw [label, label, inv_inv, add_comm]
    rcases label_cases u hu7 with e | e | e | e
    · refine ⟨a+1,b,c,d,by simp only [Multiset.card_cons]; omega, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | intro x y
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
            ← mul_assoc, pair_prod u hu, hp, e, map_ofNat, pow_succ]
          ac_rfl
        | simp [ha, hb, hc, hd, hl, e, n35, n36, n32] <;> omega
    · refine ⟨a,b+1,c,d,by simp only [Multiset.card_cons]; omega, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | intro x y
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
            ← mul_assoc, pair_prod u hu, hp, e, map_ofNat, pow_succ]
          ac_rfl
        | simp [ha, hb, hc, hd, hl, e, n35.symm, n56, n52] <;> omega
    · refine ⟨a,b,c+1,d,by simp only [Multiset.card_cons]; omega, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | intro x y
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
            ← mul_assoc, pair_prod u hu, hp, e, map_ofNat, pow_succ]
          ac_rfl
        | simp [ha, hb, hc, hd, hl, e, n36.symm, n56.symm, n62] <;> omega
    · refine ⟨a,b,c,d+1,by simp only [Multiset.card_cons]; omega, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | intro x y
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
            ← mul_assoc, pair_prod u hu, hp, e, map_neg, map_ofNat, pow_succ]
          ac_rfl
        | simp [ha, hb, hc, hd, hl, e, n32.symm, n52.symm, n62.symm] <;> omega

/-- The formula in the original variables, with the Legendre sign ε. -/
theorem signed_factorization (s : Multiset K) (ε : K) (hε : ε ^ 2 = 1)
    (hinv : s.map Inv.inv = s) (h7 : ∀ u ∈ s, u ^ 7 = ε) (heven : Even s.card)
    (φ : K →+* R) :
    ∃ a b c d : ℕ, s.card = 2 * (a + b + c + d) ∧
      s.countP (fun u => label (ε * u) = 3) = 2 * a ∧
      s.countP (fun u => label (ε * u) = 5) = 2 * b ∧
      s.countP (fun u => label (ε * u) = 6) = 2 * c ∧
      s.countP (fun u => label (ε * u) = -2) = 2 * d ∧
      ∀ x y : R, (s.map (fun u => x - φ u * y)).prod =
        quad x y (3 * φ ε) ^ a * quad x y (5 * φ ε) ^ b *
        quad x y (6 * φ ε) ^ c * quad x y (-2 * φ ε) ^ d := by
  let t := s.map (fun u => ε * u)
  have hi : ε⁻¹ = ε := (inv_eq_of_mul_eq_one_right (by rwa [← sq] : ε * ε = 1))
  have ht : t.map Inv.inv = t := by
    have aux (u : K) : (ε * u)⁻¹ = ε * u⁻¹ := by rw [mul_inv, hi]
    show (s.map (fun u => ε * u)).map Inv.inv = s.map (fun u => ε * u)
    calc
      _ = (s.map Inv.inv).map (fun u => ε * u) := by
        rw [Multiset.map_map, Multiset.map_map]
        exact congrArg (fun f => Multiset.map f s) (funext aux)
      _ = _ := by rw [hinv]
  have ht7 : ∀ u ∈ t, u ^ 7 = 1 := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hu
    rw [mul_pow, h7 v hv, ← pow_succ, show 7+1 = 2*4 by decide, pow_mul, hε, one_pow]
  have hcard : t.card = s.card := Multiset.card_map ..
  obtain ⟨a,b,c,d,hn,ha,hb,hc,hd,hp⟩ := factorization t ht ht7 (by rwa [hcard]) φ
  refine ⟨a,b,c,d,by rwa [hcard] at hn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.countP_eq_card_filter]
    simpa only [t, Multiset.countP_map] using ha
  · rw [Multiset.countP_eq_card_filter]
    simpa only [t, Multiset.countP_map] using hb
  · rw [Multiset.countP_eq_card_filter]
    simpa only [t, Multiset.countP_map] using hc
  · rw [Multiset.countP_eq_card_filter]
    simpa only [t, Multiset.countP_map] using hd
  · intro x y
    have hm : φ ε ^ 2 = 1 := by rw [← map_pow, hε, map_one]
    have hquad (z : R) : quad x (φ ε * y) z = quad x y (z * φ ε) := by
      rw [quad, quad, mul_pow, hm]
      ring
    have hlin (u : K) : x - φ (ε * u) * (φ ε * y) = x - φ u * y := by
      rw [map_mul]
      linear_combination -(φ u * y) * hm
    specialize hp x (φ ε * y)
    simpa only [t, Multiset.map_map, Function.comp_def, hlin, hquad] using hp

end MonskyThirteen
