import Mathlib

namespace OMA.S_oeis_a123365
noncomputable def cubes (k : ℕ) : ℕ := Nat.card (Set.range fun x : ZMod k => x ^ 3)
end OMA.S_oeis_a123365

open OMA.S_oeis_a123365

lemma card_range_cube_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Nat.card (Set.range fun x : R => x ^ 3) = Nat.card (Set.range fun x : S => x ^ 3) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun y => ⟨e y.1, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := y.2; exact ⟨e x, by simp [← hx, map_pow]⟩
  · intro a b h; apply Subtype.ext; simpa using congrArg Subtype.val h
  · rintro ⟨y, x, rfl⟩
    exact ⟨⟨e.symm (x^3), e.symm x, by simp [map_pow]⟩, by simp⟩

lemma card_range_cube_prod (R S : Type*) [CommRing R] [CommRing S] :
    Nat.card (Set.range fun x : R × S => x ^ 3) =
      Nat.card (Set.range fun x : R => x ^ 3) * Nat.card (Set.range fun x : S => x ^ 3) := by
  have : (Set.range fun x : R × S => x ^ 3) =
      (Set.range fun x : R => x ^ 3) ×ˢ (Set.range fun x : S => x ^ 3) := by
    ext ⟨a, b⟩
    simp only [Set.mem_range, Set.mem_prod, Prod.ext_iff, Prod.pow_fst, Prod.pow_snd]
    constructor
    · rintro ⟨⟨x, y⟩, h1, h2⟩; exact ⟨⟨x, h1⟩, ⟨y, h2⟩⟩
    · rintro ⟨⟨x, h1⟩, ⟨y, h2⟩⟩; exact ⟨⟨x, y⟩, h1, h2⟩
  rw [this, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]

lemma cubes_mul {m n : ℕ} (h : m.Coprime n) : cubes (m * n) = cubes m * cubes n := by
  unfold cubes
  rw [card_range_cube_equiv (ZMod.chineseRemainder h), card_range_cube_prod]


lemma cubes_le (n : ℕ) [NeZero n] : cubes n ≤ n := by
  unfold cubes
  calc Nat.card (Set.range fun x : ZMod n => x ^ 3) ≤ Nat.card (ZMod n) := Finite.card_subtype_le _
    _ = n := Nat.card_zmod n

lemma cubes_one : cubes 1 = 1 := by
  unfold cubes
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, 0, by simp⟩⟩⟩

lemma cubes_prime_two {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) : cubes p = p := by
  haveI := Fact.mk hp
  unfold cubes
  have : (Set.range fun x : ZMod p => x ^ 3) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    refine ⟨y ^ ((2*p-1)/3), ?_⟩
    simp only
    rw [← pow_mul]
    have h : (2*p-1)/3*3 = p + (p-1) := by omega
    rw [h, pow_add, ZMod.pow_card]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [ZMod.pow_card_sub_one_eq_one hy, mul_one]
  rw [this, Nat.card_univ, Nat.card_zmod]

lemma cube_range_prime (p : ℕ) [Fact p.Prime] :
    (Set.range fun x : ZMod p => x ^ 3) =
      insert 0 (Units.val '' (((powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range : Set (ZMod p)ˣ))) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, SetLike.mem_coe,
    MonoidHom.mem_range, powMonoidHom_apply]
  constructor
  · rintro ⟨x, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx
    · left; simp
    · right; exact ⟨(Units.mk0 x hx)^3, ⟨Units.mk0 x hx, rfl⟩, by simp⟩
  · rintro (rfl | ⟨u, ⟨v, rfl⟩, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨v, by simp⟩

lemma cubes_prime (p : ℕ) (hp : p.Prime) : cubes p = 1 + (p - 1) / Nat.gcd (p - 1) 3 := by
  haveI := Fact.mk hp
  unfold cubes
  rw [cube_range_prime, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem,
    Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq]
  · have h := IsCyclic.card_powMonoidHom_range (G := (ZMod p)ˣ) 3
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at h
    change Nat.card (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range + 1 = _
    rw [h]; ring
  · rintro ⟨u, _, hu⟩; exact u.ne_zero hu

lemma cubes_prime_one {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 1) : 3 * cubes p = p + 2 := by
  rw [cubes_prime p hp]
  have : Nat.gcd (p - 1) 3 = 3 := Nat.gcd_eq_right (by omega)
  rw [this]; omega


lemma cubes_odd (n : ℕ) (hn : Odd n) : Odd (cubes n) := by
  classical
  haveI : NeZero n := ⟨by rintro rfl; simp at hn⟩
  unfold cubes
  set S := Set.range fun x : ZMod n => x ^ 3 with hS
  have hneg : ∀ y ∈ S, -y ∈ S := by rintro y ⟨x, rfl⟩; exact ⟨-x, by ring⟩
  have h0 : (0 : ZMod n) ∈ S := ⟨0, by ring⟩
  have h2 : IsUnit (2 : ZMod n) := by
    have := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)
    simpa using this
  let f : Function.End S := fun y => ⟨-y.1, hneg y.1 y.2⟩
  have hf : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    funext y
    show f (f y) = y
    apply Subtype.ext; simp [f]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2) (n := 1) hf
  have hfix : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨0, h0⟩, ?_⟩, ?_⟩
    · show f ⟨0, h0⟩ = ⟨0, h0⟩
      apply Subtype.ext; simp [f]
    · rintro ⟨⟨y, hy⟩, hfy⟩
      have hfy' : -y = y := congrArg Subtype.val hfy
      have : (2 : ZMod n) * y = 0 := by linear_combination -hfy'
      have hy0 : y = 0 := (h2.mul_right_eq_zero).mp this
      subst hy0; rfl
  rw [hfix] at hmod
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  exact hmod

lemma cubes_pp_lt {q f : ℕ} (hq : q.Prime) (h3 : q % 3 = 1) (hf : 2 ≤ f) :
    3 * cubes (q ^ f) + 1 ≤ q ^ f := by
  classical
  haveI : NeZero (q ^ f) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at h3
  haveI := ZMod.isCyclic_units_of_prime_pow q hq hq2 f
  set N := q ^ f
  let T1 : Set (ZMod N) := Units.val '' (((powMonoidHom 3 : (ZMod N)ˣ →* (ZMod N)ˣ).range : Set _))
  let T2 : Set (ZMod N) := (fun n : ℕ => ((q ^ 2 * n : ℕ) : ZMod N)) '' (↑(Finset.range (q ^ (f - 2))) : Set ℕ)
  have hsub : (Set.range fun x : ZMod N => x ^ 3) ⊆ T1 ∪ T2 := by
    rintro y ⟨x, rfl⟩
    by_cases hx : IsUnit x
    · left
      exact ⟨hx.unit ^ 3, ⟨hx.unit, rfl⟩, by simp⟩
    · right
      have hxv : x = ((x.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val x).symm
      rw [hxv, ZMod.isUnit_iff_coprime] at hx
      have hdvd : q ∣ x.val := by
        by_contra hnd
        exact hx (Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd)))
      obtain ⟨m, hm⟩ := hdvd
      set M := q * m ^ 3
      refine ⟨M % q ^ (f - 2), by simpa using Nat.mod_lt _ (pow_pos hq.pos _), ?_⟩
      simp only
      rw [hxv, hm]
      have hdecomp : q ^ 2 * M = q ^ 2 * (M % q ^ (f - 2)) + N * (M / q ^ (f - 2)) := by
        have := Nat.mod_add_div M (q ^ (f - 2))
        have hN : N = q ^ 2 * q ^ (f - 2) := by
          show q ^ f = _; rw [← pow_add]; congr 1; omega
        rw [hN]; nlinarith [this]
      have hcast : ((q ^ 2 * M : ℕ) : ZMod N) = ((q ^ 2 * (M % q ^ (f - 2)) : ℕ) : ZMod N) := by
        rw [hdecomp, Nat.cast_add, Nat.cast_mul (N : ℕ), ZMod.natCast_self, zero_mul, add_zero]
      rw [← hcast]
      push_cast [M]; ring
  have hT1 : 3 * T1.ncard = q ^ (f - 1) * (q - 1) := by
    rw [Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq]
    change 3 * Nat.card (powMonoidHom 3 : (ZMod N)ˣ →* (ZMod N)ˣ).range = _
    rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hq (by omega)]
    have hd : 3 ∣ q ^ (f - 1) * (q - 1) := Dvd.dvd.mul_left (by omega) _
    rw [Nat.gcd_eq_right hd]
    exact Nat.mul_div_cancel' hd
  have hT2 : T2.ncard ≤ q ^ (f - 2) := by
    calc T2.ncard ≤ (↑(Finset.range (q ^ (f - 2))) : Set ℕ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = q ^ (f - 2) := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hS : (Set.range fun x : ZMod N => x ^ 3).ncard ≤ T1.ncard + T2.ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  unfold cubes
  rw [Nat.card_coe_set_eq]
  have hq7 : 7 ≤ q := by
    have h4 : q ≠ 4 := by rintro rfl; norm_num at hq
    have := hq.two_le; omega
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  have e1 : g + 2 - 1 = g + 1 := by omega
  have e2 : g + 2 - 2 = g := by omega
  rw [e1] at hT1; rw [e2] at hT2
  show _ ≤ q ^ (g + 2)
  have hpos : 1 ≤ q ^ g := Nat.one_le_pow _ _ hq.pos
  have hq1 : q - 1 + 1 = q := by omega
  have : q ^ (g + 1) * (q - 1) + 3 * q ^ g + 1 ≤ q ^ (g + 2) := by
    rw [pow_succ, pow_succ, pow_succ]
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    have h6 : 6 ≤ r := by omega
    have hX : 1 ≤ (r + 1) ^ g := by rw [← hr]; exact hpos
    nlinarith
  omega

def Class2 (n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → p % 3 = 2
def Squarefull (n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- Lemma R (open): s = 1 or s a prime ≡ 1 (mod 3); Q > 1 squarefull, all primes ≡ 2 (mod 3). -/
def LemmaR : Prop := ∀ s Q : ℕ, (s = 1 ∨ (s.Prime ∧ s % 3 = 1)) → 1 < Q → Class2 Q → Squarefull Q →
  (s + 2) * cubes Q ≠ s * Q + 2

lemma cubes_pp_le {q f : ℕ} (hq : q.Prime) (h3 : q % 3 = 1) (hf : 1 ≤ f) :
    3 * cubes (q ^ f) ≤ q ^ f + 2 := by
  rcases Nat.eq_or_lt_of_le hf with rfl | h
  · rw [pow_one]; exact (cubes_prime_one hq h3).le
  · have := cubes_pp_lt hq h3 h; omega

lemma seven_le {q : ℕ} (hq : q.Prime) (h3 : q % 3 = 1) : 7 ≤ q := by
  have h4 : q ≠ 4 := by rintro rfl; norm_num at hq
  have := hq.two_le; omega

lemma mod3_one {q k : ℕ} (hq : q.Prime) (hqk : q ∣ k) (hk3 : k % 3 = 1) (hq3 : ¬ q % 3 = 2) :
    q % 3 = 1 := by
  have hne : q ≠ 3 := by rintro rfl; omega
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h | h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)).symm hne
  · exact h
  · exact absurd h hq3

lemma split_prime {k q : ℕ} (hq : q.Prime) (hk : k ≠ 0) (hqk : q ∣ k) :
    ∃ f k', 1 ≤ f ∧ k = q ^ f * k' ∧ q.Coprime k' ∧ 0 < k' :=
  ⟨k.factorization q, k / q ^ k.factorization q, hq.factorization_pos_of_dvd hk hqk,
    (Nat.ordProj_mul_ordCompl_eq_self k q).symm, Nat.coprime_ordCompl hq hk, Nat.ordCompl_pos q hk⟩

lemma odd_of_s {s : ℕ} (hs : s = 1 ∨ (s.Prime ∧ s % 3 = 1)) : Odd s := by
  rcases hs with rfl | ⟨hp, h3⟩
  · exact odd_one
  · exact hp.odd_of_ne_two (by rintro rfl; norm_num at h3)

/-- core reduction: s = 1 or s prime ≡ 1 mod 3, B ≥ 1, Class2 B, (s+2) c(B) = s B + 2 ⇒ B = 1. -/
lemma class2_reduce (hR : LemmaR) {s B : ℕ} (hs : s = 1 ∨ (s.Prime ∧ s % 3 = 1)) (hB : 1 ≤ B)
    (hc : Class2 B) (heq : (s + 2) * cubes B = s * B + 2) : B = 1 := by
  by_contra hne
  have hB1 : 1 < B := by omega
  by_cases hsf : Squarefull B
  · exact hR s B hs hB1 hc hsf heq
  · simp only [Squarefull, not_forall] at hsf
    obtain ⟨p, hp, hpB, hp2⟩ := hsf
    obtain ⟨B', rfl⟩ := hpB
    have hpB' : ¬ p ∣ B' := by
      rintro ⟨t, rfl⟩; exact hp2 ⟨t, by ring⟩
    have hcop : p.Coprime B' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpB'
    have hp3 : p % 3 = 2 := hc p hp (dvd_mul_right _ _)
    rw [cubes_mul hcop, cubes_prime_two hp hp3] at heq
    have hpd : p ∣ 2 := by
      have : p ∣ (s + 2) * (p * cubes B') := ⟨(s + 2) * cubes B', by ring⟩
      rw [heq] at this
      exact (Nat.dvd_add_right ⟨s * B', by ring⟩).mp this
    have hp2' : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
    subst hp2'
    have hodd : Odd B' := Nat.odd_iff.mpr (by omega)
    have hcodd : Odd (cubes B') := cubes_odd B' hodd
    have hsodd : Odd s := odd_of_s hs
    have h : (s + 2) * cubes B' = s * B' + 1 := by linarith
    have h1 : Odd ((s + 2) * cubes B') := (hsodd.add_even even_two).mul hcodd
    rw [h] at h1
    exact (Nat.not_even_iff_odd.mpr h1) (hsodd.mul hodd).add_one

theorem main_of_R (hR : LemmaR) :
    {k : ℕ | 1 ≤ k ∧ 3 * cubes k = k + 2} = {1} ∪ {p : ℕ | p.Prime ∧ p % 6 = 1} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk, heq⟩
    have hk3 : k % 3 = 1 := by omega
    by_cases hc2 : Class2 k
    · left
      exact class2_reduce hR (Or.inl rfl) hk hc2 (by linarith)
    · simp only [Class2, not_forall] at hc2
      obtain ⟨q, hq, hqk, hq3⟩ := hc2
      have h3 := mod3_one hq hqk hk3 hq3
      have hq7 := seven_le hq h3
      obtain ⟨f, k', hf, rfl, hcop, hk'⟩ := split_prime hq (by omega) hqk
      rw [cubes_mul (Nat.Coprime.pow_left f hcop)] at heq
      have hck' : cubes k' ≤ k' := by haveI : NeZero k' := ⟨by omega⟩; exact cubes_le k'
      rcases Nat.eq_or_lt_of_le hf with rfl | hf2
      · -- f = 1
        rw [pow_one] at heq ⊢
        have h3q := cubes_prime_one hq h3
        have heq' : (q + 2) * cubes k' = q * k' + 2 := by
          rw [← h3q]; linarith
        by_cases hc2' : Class2 k'
        · right
          have := class2_reduce hR (Or.inr ⟨hq, h3⟩) hk' hc2' heq'
          subst this
          refine ⟨by simpa using hq, ?_⟩
          have := hq.eq_one_or_self_of_dvd 2
          have h2 : ¬ 2 ∣ q := by
            intro h; rcases this h with h | h <;> omega
          simp only [mul_one]; omega
        · exfalso
          simp only [Class2, not_forall] at hc2'
          obtain ⟨r, hr, hrk, hr3⟩ := hc2'
          have hk3' : k' % 3 = 1 ∨ k' % 3 = 2 := by
            have : ¬ 3 ∣ k' := fun h => by
              have := Dvd.dvd.mul_left h q; omega
            omega
          have hr1 : r % 3 = 1 := by
            have hne : r ≠ 3 := by
              rintro rfl
              have := Dvd.dvd.mul_left hrk q; omega
            rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h | h | h
            · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
                (Nat.dvd_of_mod_eq_zero h)).symm hne
            · exact h
            · exact absurd h hr3
          have hr7 := seven_le hr hr1
          obtain ⟨g, k'', hg, rfl, hcop', hk''⟩ := split_prime hr (by omega) hrk
          rw [cubes_mul (Nat.Coprime.pow_left g hcop')] at heq'
          have hb := cubes_pp_le hr hr1 hg
          have hck'' : cubes k'' ≤ k'' := by haveI : NeZero k'' := ⟨by omega⟩; exact cubes_le k''
          have hR7 : 7 ≤ r ^ g := le_trans hr7 (Nat.le_self_pow (by omega) r)
          set R := r ^ g
          set A := cubes R
          set C := cubes k''
          have e1 : (q + 2) * (3 * A) * C = 3 * (q * (R * k'') + 2) := by
            rw [← heq']; ring
          have e2 : (q + 2) * (3 * A) * C ≤ (q + 2) * (R + 2) * k'' :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hck''
          have e3 : (q + 2) * (R + 2) ≤ 3 * q * R := by nlinarith
          have e4 : (q + 2) * (R + 2) * k'' ≤ 3 * q * R * k'' := Nat.mul_le_mul_right _ e3
          nlinarith
      · -- f ≥ 2
        exfalso
        have hb := cubes_pp_lt hq h3 hf2
        set Q := q ^ f
        set A := cubes Q
        set C := cubes k'
        have := Nat.mul_le_mul hb hck'
        nlinarith
  · rintro (rfl | ⟨hp, h6⟩)
    · exact ⟨le_refl _, by rw [cubes_one]⟩
    · exact ⟨hp.one_lt.le, cubes_prime_one hp (by omega)⟩



/-- If all units of `ZMod N` are cubes, `cubes N = φ N + #(non-unit cubes)`. -/
lemma cubes_split (N : ℕ) [NeZero N] (h : (Nat.card (ZMod N)ˣ).Coprime 3) :
    cubes N = N.totient + ((Set.range fun x : ZMod N => x ^ 3) \ {x | IsUnit x}).ncard := by
  classical
  unfold cubes
  rw [Nat.card_coe_set_eq, ← Set.ncard_inter_add_ncard_diff_eq_ncard _ {x : ZMod N | IsUnit x}]
  congr 1
  have hU : (Set.range fun x : ZMod N => x ^ 3) ∩ {x | IsUnit x} = Units.val '' Set.univ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_setOf_eq, Set.image_univ]
    constructor
    · rintro ⟨_, hy⟩; exact ⟨hy.unit, rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨⟨((powCoprime h).symm u : ZMod N), ?_⟩, u.isUnit⟩
      have := (powCoprime h).apply_symm_apply u
      rw [powCoprime_apply] at this
      rw [← Units.val_pow_eq_pow_val, this]
  rw [hU, Set.ncard_image_of_injective _ Units.val_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

lemma coprime_card_units {p e : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (he : 1 ≤ e) :
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (Nat.card (ZMod (p ^ e))ˣ).Coprime 3 := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  apply Nat.Coprime.mul
  · apply Nat.Coprime.pow_left
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega

lemma nonunit_dvd {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)] (x : ZMod (p ^ e))
    (hx : ¬ IsUnit x) : p ∣ x.val := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  by_contra hnd
  exact hx (Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)))

lemma natCast_nonunit {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (m : ℕ) :
    ¬ IsUnit ((p * m : ℕ) : ZMod (p ^ e)) := by
  rw [ZMod.isUnit_iff_coprime]
  intro hc
  have := Nat.Coprime.coprime_dvd_left (dvd_mul_right p m) hc
  have := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) this
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this dvd_rfl)

lemma cast_scale {p f : ℕ} (hp : 0 < p) (a b : ℕ) :
    ((a : ZMod (p ^ f)) = b) ↔ (((p ^ 3 * a : ℕ) : ZMod (p ^ (f + 3))) = ((p ^ 3 * b : ℕ) : ZMod _)) := by
  have hp3 : p ^ (f + 3) = p ^ 3 * p ^ f := by rw [pow_add, mul_comm]
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', hp3, Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left]
  constructor
  · intro h; rw [h]
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp 3) h

lemma cubes_pp_small {p e : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (he1 : 1 ≤ e) (he2 : e ≤ 3) :
    cubes (p ^ e) = (p ^ e).totient + 1 := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [cubes_split _ (coprime_card_units hp h3 he1)]
  congr 1
  rw [Set.ncard_eq_one]
  refine ⟨0, ?_⟩
  ext y
  simp only [Set.mem_diff, Set.mem_range, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    have hx : ¬ IsUnit x := fun hx => hy (hx.pow 3)
    obtain ⟨m, hm⟩ := nonunit_dvd hp he1 x hx
    rw [← ZMod.natCast_zmod_val x, hm]
    have : (p ^ e : ℕ) ∣ (p * m) ^ 3 := by
      rw [mul_pow]; exact Dvd.dvd.mul_right (pow_dvd_pow p he2) _
    rw [← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr this]
  · rintro rfl
    refine ⟨⟨0, by ring⟩, ?_⟩
    have := natCast_nonunit hp he1 0
    simpa using this

lemma cubes_pp_rec {p f : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) :
    cubes (p ^ (f + 3)) = (p ^ (f + 3)).totient + cubes (p ^ f) := by
  haveI : NeZero (p ^ (f + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero (p ^ f) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [cubes_split _ (coprime_card_units hp h3 (by omega))]
  congr 1
  unfold cubes
  rw [Nat.card_coe_set_eq]
  let ψ : ZMod (p ^ f) → ZMod (p ^ (f + 3)) := fun z => ((p ^ 3 * z.val : ℕ) : ZMod _)
  have hψ : Function.Injective ψ := by
    intro a b hab
    have := (cast_scale (p := p) (f := f) hp.pos a.val b.val).mpr hab
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  have himg : (Set.range fun x : ZMod (p ^ (f + 3)) => x ^ 3) \ {x | IsUnit x} =
      ψ '' (Set.range fun x : ZMod (p ^ f) => x ^ 3) := by
    ext y
    simp only [Set.mem_diff, Set.mem_range, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨x, rfl⟩, hy⟩
      have hx : ¬ IsUnit x := fun hx => hy (hx.pow 3)
      obtain ⟨m, hm⟩ := nonunit_dvd hp (by omega) x hx
      refine ⟨(m : ZMod (p ^ f)) ^ 3, ⟨m, rfl⟩, ?_⟩
      rw [← ZMod.natCast_zmod_val x, hm]
      show ((p ^ 3 * ((m : ZMod (p ^ f)) ^ 3).val : ℕ) : ZMod (p ^ (f + 3))) = _
      have : (((((m : ZMod (p ^ f)) ^ 3).val : ℕ)) : ZMod (p ^ f)) = ((m ^ 3 : ℕ) : ZMod _) := by
        rw [ZMod.natCast_zmod_val]; push_cast; ring
      rw [(cast_scale hp.pos _ _).mp this]
      push_cast; ring
    · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
      have heq : ((p * w.val : ℕ) : ZMod (p ^ (f + 3))) ^ 3 = ψ (w ^ 3) := by
        show _ = ((p ^ 3 * (w ^ 3).val : ℕ) : ZMod (p ^ (f + 3)))
        have : ((((w ^ 3).val : ℕ)) : ZMod (p ^ f)) = ((w.val ^ 3 : ℕ) : ZMod _) := by
          rw [ZMod.natCast_zmod_val]; push_cast; rw [ZMod.natCast_zmod_val]
        rw [(cast_scale hp.pos _ _).mp this]
        push_cast; ring
      refine ⟨⟨_, heq⟩, ?_⟩
      intro hu
      rw [← heq] at hu
      exact natCast_nonunit hp (by omega) w.val ((isUnit_pow_iff (by norm_num)).mp hu)
  rw [himg, Set.ncard_image_of_injective _ hψ]

lemma cubes_pos (n : ℕ) [NeZero n] : 1 ≤ cubes n := by
  unfold cubes
  exact Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := Set.range fun x : ZMod n => x ^ 3)).ne'

lemma cubes_pp_bounds {p g : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) :
    p * p * p ^ g + 1 ≤ cubes (p ^ (g + 2)) + p * p ^ g ∧
      cubes (p ^ (g + 2)) + p * p ^ g ≤ p * p * p ^ g + p ^ g := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have htot : (p ^ (g + 2)).totient = p * p ^ g * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]; rw [show g + 2 - 1 = g + 1 by omega, pow_succ]; ring
  have hsplit : p * p * p ^ g = p * p ^ g * (p - 1) + p * p ^ g := by
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [cubes_pp_small hp h3 (by norm_num) (by norm_num), htot]
    simp only [pow_zero, mul_one] at hsplit ⊢
    constructor <;> omega
  · obtain ⟨f, rfl⟩ : ∃ f, g = f + 1 := ⟨g - 1, by omega⟩
    have he : f + 1 + 2 = f + 3 := by ring
    rw [he, cubes_pp_rec hp h3, htot]
    haveI : NeZero (p ^ f) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have h1 := cubes_pos (p ^ f)
    have h2 := cubes_le (p ^ f)
    have h4 : p ^ f ≤ p ^ (f + 1) := Nat.pow_le_pow_right hp1 (by omega)
    constructor <;> omega

lemma R_single {s p g : ℕ} (hs : s = 1 ∨ (s.Prime ∧ s % 3 = 1)) (hp : p.Prime) (h3 : p % 3 = 2) :
    (s + 2) * cubes (p ^ (g + 2)) ≠ s * p ^ (g + 2) + 2 := by
  intro heq
  obtain ⟨hlo, hhi⟩ := cubes_pp_bounds (g := g) hp h3
  set X := p ^ g
  set C := cubes (p ^ (g + 2))
  have hX : 1 ≤ X := Nat.one_le_pow _ _ hp.pos
  have hQ : p ^ (g + 2) = p * p * X := by rw [pow_add]; ring
  rw [hQ] at heq
  have hsodd := odd_of_s hs
  have hs1 : 1 ≤ s := hsodd.pos
  have hp2 := hp.two_le
  -- lower bound ⇒ 2p < s + 2
  have hA : 2 * p < s + 2 := by
    by_contra hcon
    push Not at hcon
    have : (s + 2) * (p * X) ≤ 2 * p * (p * X) := Nat.mul_le_mul_right _ hcon
    nlinarith
  -- upper bound ⇒ s (p - 1) < 2 (p² - p + 1), written without subtraction
  have hB : s * p + 2 * p < 2 * p * p + s + 2 := by
    by_contra hcon
    push Not at hcon
    have : (2 * p * p + s + 2) * X ≤ (s * p + 2 * p) * X := Nat.mul_le_mul_right _ hcon
    nlinarith
  have hs' : s = 1 ∨ s % 3 = 1 := by rcases hs with h | ⟨_, h⟩ <;> [left; right] <;> exact h
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · -- p = 2
    have : p = 2 := by omega
    subst this
    rcases hs with rfl | ⟨hsp, hs3⟩
    · omega
    · have : s = 4 := by omega
      subst this; norm_num at hsp
  · have hs2 : s ≤ 2 * p := by
      by_contra hcon
      push Not at hcon
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      have : (2 * (r + 1) + 1) * r ≤ s * r := Nat.mul_le_mul_right _ hcon
      nlinarith
    have hs_odd : s % 2 = 1 := Nat.odd_iff.mp hsodd
    have : s = 2 * p - 1 := by omega
    omega

/-- Lemma R restricted to Q with at least two distinct prime factors (the remaining open core). -/
def LemmaR2 : Prop := ∀ s Q : ℕ, (s = 1 ∨ (s.Prime ∧ s % 3 = 1)) → 1 < Q → Class2 Q → Squarefull Q →
  (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Q ∧ q ∣ Q) → (s + 2) * cubes Q ≠ s * Q + 2

lemma LemmaR_of_R2 (h : LemmaR2) : LemmaR := by
  intro s Q hs hQ hc hsf
  by_cases hm : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Q ∧ q ∣ Q
  · exact h s Q hs hQ hc hsf hm
  · push Not at hm
    obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd (show Q ≠ 1 by omega)
    have huniq : ∀ {d : ℕ}, d.Prime → d ∣ Q → d = p := by
      intro d hd hdQ
      by_contra hne
      exact hm d p hd hp hne hdQ hpQ
    obtain ⟨e, rfl⟩ : ∃ e, Q = p ^ e :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (show Q ≠ 0 by omega) huniq⟩
    have he : 2 ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hsf p hp hpQ)
    obtain ⟨g, rfl⟩ : ∃ g, e = g + 2 := ⟨e - 2, by omega⟩
    exact R_single hs hp (hc p hp hpQ)

theorem main_of_R2 (hR : LemmaR2) :
    {k : ℕ | 1 ≤ k ∧ 3 * cubes k = k + 2} = {1} ∪ {p : ℕ | p.Prime ∧ p % 6 = 1} :=
  main_of_R (LemmaR_of_R2 hR)
