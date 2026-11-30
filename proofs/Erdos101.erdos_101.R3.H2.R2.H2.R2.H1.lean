import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2
-- Credit: @cole-dexter
--
-- Anchor deletion.  With N = 16 s^2 C + 4 C + 1 and U = T \ B:
-- (1) 2|B| <= |T| because |B|^2 <= C|T|;
-- (2) a 4-point line of T either misses B (then it is a 4-point line of U) or is line[b,t] with
--     b in B, t in T, so |L4(T)| <= |L4(U)| + |B||T|, and 4 s |B| <= |T|;
-- (3) three points of U on an anchor join plus the two anchors would be five collinear points;
-- (4) if two of the four anchors coincide, both anchor lines pass through that anchor and p.

open EuclideanGeometry

namespace OMA.StepAnchorDelete

lemma line_eq_of_mem {p q b t : ℝ²} (hpq : p ≠ q) (hbt : b ≠ t)
    (hb : b ∈ line[ℝ, p, q]) (ht : t ∈ line[ℝ, p, q]) : line[ℝ, b, t] = line[ℝ, p, q] := by
  have hcol : Collinear ℝ ({b, t, p, q} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hb ht
  have h1 := hcol.affineSpan_eq_of_ne (p₁ := b) (p₂ := t) (by simp) (by simp) hbt
  have h2 := hcol.affineSpan_eq_of_ne (p₁ := p) (p₂ := q) (by simp) (by simp) hpq
  rw [h1, h2]

lemma lines_eq {a b c d x p : ℝ²} (hab : a ≠ b) (hcd : c ≠ d) (hxp : x ≠ p)
    (hx1 : x ∈ line[ℝ, a, b]) (hx2 : x ∈ line[ℝ, c, d])
    (hp1 : p ∈ line[ℝ, a, b]) (hp2 : p ∈ line[ℝ, c, d]) :
    line[ℝ, a, b] = line[ℝ, c, d] :=
  (line_eq_of_mem hab hxp hx1 hp1).symm.trans (line_eq_of_mem hcd hxp hx2 hp2)

lemma lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      (fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2]) '' ((S ×ˢ S : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²)) := by
  intro L hL
  obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := hL
  exact ⟨(p, q), by simpa using ⟨hp, hq⟩, rfl⟩

lemma lines_finite (k : ℕ) (S : Finset ℝ²) : (linesWithPointsFor k (S : Set ℝ²)).Finite :=
  ((Finset.finite_toSet _).image _).subset (lines_subset_image k S)

end OMA.StepAnchorDelete

open OMA.StepAnchorDelete in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H1 := by
  classical
  intro s C hs
  refine ⟨16 * (s ^ 2 * C) + 4 * C + 1, ?_⟩
  intro T B hN hnc hBT hBC hgen hdense U
  have hU : U = T \ B := rfl
  clear_value U
  subst hU
  have hTpos : 0 < T.card := by omega
  have hcardU : (T \ B).card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
  have h2B : 2 * B.card ≤ T.card := by
    by_contra hlt
    push_neg at hlt
    have h1 : T.card * T.card < (2 * B.card) * (2 * B.card) := Nat.mul_lt_mul'' hlt hlt
    have h2 : T.card * T.card < (4 * C) * T.card := by nlinarith
    have h3 : T.card < 4 * C := Nat.lt_of_mul_lt_mul_right h2
    omega
  have h4sB : 4 * s * B.card ≤ T.card := by
    by_contra hlt
    push_neg at hlt
    have h1 : T.card * T.card < (4 * s * B.card) * (4 * s * B.card) := Nat.mul_lt_mul'' hlt hlt
    have h2 : T.card * T.card < (16 * (s ^ 2 * C)) * T.card := by nlinarith
    have h3 : T.card < 16 * (s ^ 2 * C) := Nat.lt_of_mul_lt_mul_right h2
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- the count of four-point lines
    have hsub : linesWithPointsFor 4 (T : Set ℝ²) ⊆
        linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∪
          (fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2]) ''
            ((B ×ˢ T : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²)) := by
      intro L hL
      obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩ := hL
      by_cases hB : ∃ b ∈ B, b ∈ line[ℝ, p, q]
      · right
        obtain ⟨b, hb, hbL⟩ := hB
        by_cases hpb : p = b
        · subst hpb
          exact ⟨(p, q), by simpa using ⟨hb, hq⟩, rfl⟩
        · exact ⟨(b, p), by simpa using ⟨hb, hp⟩,
            line_eq_of_mem hpq (Ne.symm hpb) hbL (left_mem_affineSpan_pair ℝ p q)⟩
      · left
        push_neg at hB
        have hpU : p ∈ ((T \ B : Finset ℝ²) : Set ℝ²) := by
          simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe]
          exact ⟨hp, fun h => hB p h (left_mem_affineSpan_pair ℝ p q)⟩
        have hqU : q ∈ ((T \ B : Finset ℝ²) : Set ℝ²) := by
          simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe]
          exact ⟨hq, fun h => hB q h (right_mem_affineSpan_pair ℝ p q)⟩
        refine ⟨⟨p, hpU, q, hqU, hpq, rfl⟩, ?_⟩
        have hset : (↑(line[ℝ, p, q]) ∩ ((T \ B : Finset ℝ²) : Set ℝ²)) =
            (↑(line[ℝ, p, q]) ∩ (T : Set ℝ²)) := by
          ext x
          simp only [Set.mem_inter_iff, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe,
            SetLike.mem_coe]
          constructor
          · rintro ⟨h1, h2, _⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, h2, fun h => hB x h h1⟩
        rw [hset]
        exact hcard
    have hfin : (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∪
          (fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2]) ''
            ((B ×ˢ T : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²))).Finite :=
      (lines_finite 4 (T \ B)).union ((Finset.finite_toSet _).image _)
    have h1 := Set.ncard_le_ncard hsub hfin
    have h2 := Set.ncard_union_le (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²))
      ((fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2]) ''
            ((B ×ˢ T : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²)))
    have h3 : ((fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2]) ''
            ((B ×ˢ T : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²))).ncard ≤ B.card * T.card := by
      refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset, Finset.card_product]
    have h4 : (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard + B.card * T.card := by
      omega
    have h5 : s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        s * ((linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard + B.card * T.card) :=
      Nat.mul_le_mul_left s h4
    have h6 : 4 * s * B.card * T.card ≤ T.card * T.card := Nat.mul_le_mul_right _ h4sB
    nlinarith
  · -- two-point cap on anchor joins
    intro a ha b hb hab
    by_contra hgt
    push_neg at hgt
    obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hu1 hu2 hu3
    have hA : ({u1, u2, u3, a, b} : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hu1.1.1
      · exact hu2.1.1
      · exact hu3.1.1
      · exact hBT ha
      · exact hBT hb
    have n2 : ({a, b} : Set ℝ²).ncard = 2 := Set.ncard_pair hab
    have n3 : ({u3, a, b} : Set ℝ²).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun e => hu3.1.2 (e ▸ ha), fun e => hu3.1.2 (e ▸ hb)⟩) (Set.toFinite _), n2]
    have n4 : ({u2, u3, a, b} : Set ℝ²).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨h23, fun e => hu2.1.2 (e ▸ ha), fun e => hu2.1.2 (e ▸ hb)⟩) (Set.toFinite _), n3]
    have n5 : ({u1, u2, u3, a, b} : Set ℝ²).ncard = 5 := by
      rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨h12, h13, fun e => hu1.1.2 (e ▸ ha), fun e => hu1.1.2 (e ▸ hb)⟩)
        (Set.toFinite _), n4]
    exact hnc _ hA (Set.toFinite _) n5
      (collinear_insert_insert_insert_of_mem_affineSpan_pair hu1.2 hu2.2 hu3.2)
  · -- four pairwise distinct anchors
    intro p hp
    rw [Finset.mem_sdiff] at hp
    rcases hgen p hp.1 with hpB | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hpab, hpcd⟩
    · exact absurd hpB hp.2
    · have hpa : a ≠ p := fun e => hp.2 (e ▸ ha)
      have hpb : b ≠ p := fun e => hp.2 (e ▸ hb)
      refine ⟨a, ha, b, hb, c, hc, d, hd, hab, ?_, ?_, ?_, ?_, hcd, hne, hpab, hpcd⟩
      · intro e
        exact hne (lines_eq hab hcd hpa (left_mem_affineSpan_pair ℝ a b)
          (by rw [e]; exact left_mem_affineSpan_pair ℝ c d) hpab hpcd)
      · intro e
        exact hne (lines_eq hab hcd hpa (left_mem_affineSpan_pair ℝ a b)
          (by rw [e]; exact right_mem_affineSpan_pair ℝ c d) hpab hpcd)
      · intro e
        exact hne (lines_eq hab hcd hpb (right_mem_affineSpan_pair ℝ a b)
          (by rw [e]; exact left_mem_affineSpan_pair ℝ c d) hpab hpcd)
      · intro e
        exact hne (lines_eq hab hcd hpb (right_mem_affineSpan_pair ℝ a b)
          (by rw [e]; exact right_mem_affineSpan_pair ℝ c d) hpab hpcd)
