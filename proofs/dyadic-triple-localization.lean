import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
For exact 2-adic valuation classes the universal localization number for
positive arithmetic triples is three. Two colors suffice on [1,11], and the
ten displayed progressions on [1,12] obstruct two colors.
-/
namespace DyadicTripleLocalization

theorem valuation_tag : ∃ tag : ℕ → Fin 3, ∀ a d : ℕ, 0<a → 0<d →
    tag a=tag (a+d) → tag (a+d)=tag (a+2*d) →
    padicValNat 2 a=padicValNat 2 (a+d) ∧
    padicValNat 2 (a+d)=padicValNat 2 (a+2*d) := by
  let threeTag (n : ℕ) : ℕ :=
    (padicValNat 2 n + (n / 2^(padicValNat 2 n) / 2)%2)%3
  have val_twice {x : ℕ} (hx : 0 < x) :
      padicValNat 2 (2*x) = padicValNat 2 x+1 := by
    rw [padicValNat.mul (by decide) hx.ne',padicValNat_self]
    omega
  have tag_twice {x : ℕ} (hx : 0 < x) :
      threeTag (2*x) = (threeTag x+1)%3 := by
    dsimp only [threeTag]
    rw [val_twice hx, pow_succ, mul_comm (2^padicValNat 2 x) 2,
        Nat.mul_div_mul_left _ _ (by decide : 0<2)]
    omega
  have val_odd {x : ℕ} (hx : x%2=1) :
      padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  have tag_odd {x : ℕ} (hx : x%2=1) :
      threeTag x = (x/2)%2 := by
    dsimp only [threeTag]
    rw [val_odd hx]
    simp only [pow_zero, Nat.div_one, zero_add]
    omega
  have opposite_ends {x y z : ℕ} (hx : x%2=1) (hy : y%2=1)
      (hz : 0<z) (h : x+2*z=y)
      (hxy : threeTag (2*x)=threeTag y)
      (hyz : threeTag y=threeTag (2*(2*z))) : False := by
    rw [tag_twice (by omega),tag_odd hx,tag_odd hy] at hxy
    have hzodd : z%2=1 := by omega
    rw [tag_odd hy,tag_twice (by omega),tag_twice hz,tag_odd hzodd] at hyz
    omega
  let rec three_tag_core (x y z : ℕ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
      (ap : x+z=2*y) (hxy : threeTag x=threeTag y) (hyz : threeTag y=threeTag z) :
      padicValNat 2 x=padicValNat 2 y ∧ padicValNat 2 y=padicValNat 2 z := by
    by_cases hxo : x%2=1
    · have hzo : z%2=1 := by omega
      have hend := hxy.trans hyz
      rw [tag_odd hxo, tag_odd hzo] at hend
      have hyo : y%2=1 := by omega
      simp [val_odd hxo, val_odd hyo, val_odd hzo]
    · obtain ⟨u,rfl⟩ : ∃u, x=2*u := ⟨x/2,by omega⟩
      obtain ⟨w,rfl⟩ : ∃w, z=2*w := ⟨z/2,by omega⟩
      by_cases hyo : y%2=1
      · by_cases huo : u%2=1
        · obtain ⟨v,rfl⟩ : ∃v, w=2*v := ⟨w/2,by omega⟩
          exact (opposite_ends huo hyo (by omega) (by omega) hxy hyz).elim
        · obtain ⟨v,rfl⟩ : ∃v, u=2*v := ⟨u/2,by omega⟩
          exact (opposite_ends (by omega) hyo (by omega) (by omega) hyz.symm hxy.symm).elim
      · obtain ⟨v,rfl⟩ : ∃v, y=2*v := ⟨y/2,by omega⟩
        have hu : 0<u := by omega
        have hv : 0<v := by omega
        have hw : 0<w := by omega
        rw [tag_twice hu, tag_twice hv] at hxy
        rw [tag_twice hv, tag_twice hw] at hyz
        have bounded (n : ℕ) : threeTag n < 3 := Nat.mod_lt _ (by decide)
        have smaller := three_tag_core u v w hu hv hw (by omega)
          (by have := bounded u; have := bounded v; omega)
          (by have := bounded v; have := bounded w; omega)
        simpa only [val_twice hu,val_twice hv,val_twice hw,Nat.add_right_cancel_iff] using smaller
  termination_by x
  decreasing_by omega
  refine ⟨fun n => ⟨threeTag n, Nat.mod_lt _ (by decide)⟩, ?_⟩
  intro a d ha hd hxy hyz
  exact three_tag_core a (a+d) (a+2*d) ha (by omega) (by omega)
    (by omega) (congrArg Fin.val hxy) (congrArg Fin.val hyz)



/-- Ten crossing arithmetic progressions on nine positive integers certify that two
colors cannot localize all monochromatic three-term progressions by 2-adic valuation. -/
theorem two_colors_cross_before_thirteen (tag : ℕ → Fin 2) :
    ∃ a d : ℕ, 0<a ∧ 0<d ∧ a+2*d≤12 ∧ tag a=tag (a+d) ∧
      tag (a+d)=tag (a+2*d) ∧ ¬(padicValNat 2 a=padicValNat 2 (a+d) ∧
      padicValNat 2 (a+d)=padicValNat 2 (a+2*d)) := by
  have finite : ∀ c2 c4 c5 c6 c7 c8 c9 c10 c12 : Fin 2,
      (c2=c4 ∧ c4=c6) ∨
      (c2=c5 ∧ c5=c8) ∨
      (c2=c7 ∧ c7=c12) ∨
      (c4=c7 ∧ c7=c10) ∨
      (c4=c8 ∧ c8=c12) ∨
      (c5=c6 ∧ c6=c7) ∨
      (c6=c7 ∧ c7=c8) ∨
      (c6=c8 ∧ c8=c10) ∨
      (c6=c9 ∧ c9=c12) ∨
      (c7=c8 ∧ c8=c9)  := by
    intro c2 c4 c5 c6 c7 c8 c9 c10 c12
    by_contra! h
    fin_cases c7 <;> fin_cases c8 <;> fin_cases c4 <;> omega
  rcases finite (tag 2) (tag 4) (tag 5) (tag 6) (tag 7) (tag 8) (tag 9) (tag 10) (tag 12) with q | q | q | q | q | q | q | q | q | q
  · exact ⟨2,2,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨2,3,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨2,5,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨4,3,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨4,4,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨5,1,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨6,1,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨6,2,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨6,3,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩
  · exact ⟨7,1,by decide,by decide,by decide,q.1,q.2,by decide +kernel⟩

/-- On the preceding interval, the coloring by the second binary digit suffices. -/
theorem two_colors_localize_through_eleven :
    ∃ tag : ℕ → Fin 2, ∀ a d : ℕ, 0<a → 0<d → a+2*d≤11 →
      tag a=tag (a+d) → tag (a+d)=tag (a+2*d) →
      padicValNat 2 a=padicValNat 2 (a+d) ∧
        padicValNat 2 (a+d)=padicValNat 2 (a+2*d) := by
  let tag (n : ℕ) : Fin 2 := if n%4<2 then 0 else 1
  refine ⟨tag,?_⟩
  intro a d ha hd high
  have hA : a≤9 := by omega
  have hD : d≤5 := by omega
  interval_cases a <;> interval_cases d <;> first | omega | decide +kernel

/-- No two-color tag satisfies the unrestricted valuation-localization property. -/
theorem two_colors_cannot_localize : ¬∃ tag : ℕ → Fin 2, ∀ a d : ℕ, 0<a → 0<d →
    tag a=tag (a+d) → tag (a+d)=tag (a+2*d) →
    padicValNat 2 a=padicValNat 2 (a+d) ∧ padicValNat 2 (a+d)=padicValNat 2 (a+2*d) := by
  rintro ⟨tag,h⟩
  obtain ⟨a,d,ha,hd,_,hab,hbc,bad⟩ := two_colors_cross_before_thirteen tag
  exact bad (h a d ha hd hab hbc)

/-- Exact global threshold for palettes of two and three colors. -/
theorem sharp_tag_count :
    (∃ tag : ℕ → Fin 3, ∀ a d : ℕ, 0<a → 0<d →
      tag a=tag (a+d) → tag (a+d)=tag (a+2*d) →
      padicValNat 2 a=padicValNat 2 (a+d) ∧
        padicValNat 2 (a+d)=padicValNat 2 (a+2*d)) ∧
    ¬ (∃ tag : ℕ → Fin 2, ∀ a d : ℕ, 0<a → 0<d →
      tag a=tag (a+d) → tag (a+d)=tag (a+2*d) →
      padicValNat 2 a=padicValNat 2 (a+d) ∧
        padicValNat 2 (a+d)=padicValNat 2 (a+2*d)) := by
  refine ⟨valuation_tag,?_⟩
  rintro ⟨tag,conf⟩
  obtain ⟨a,d,ha,hd,_,h₁,h₂,hcross⟩ := two_colors_cross_before_thirteen tag
  exact hcross (conf a d ha hd h₁ h₂)

end DyadicTripleLocalization
