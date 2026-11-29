import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Two point stabilizers of order three in the affine group of order
three times a prime congruent to one modulo three. -/
namespace TriangleRegular
namespace AffineThrees

@[ext] structure Aff (p : ℕ) (U : Subgroup (ZMod p)ˣ) where
  shift : ZMod p
  slope : U

variable {p : ℕ} {U : Subgroup (ZMod p)ˣ}

private abbrev val (u:U) : ZMod p := ((u.val : (ZMod p)ˣ) : ZMod p)

instance : Group (Aff p U) where
  mul f g := ⟨f.shift+val f.slope*g.shift, f.slope*g.slope⟩
  one := ⟨0,1⟩
  inv f := ⟨-val (f.slope⁻¹)*f.shift, f.slope⁻¹⟩
  one_mul f := by
    ext : 1
    · change 0+1*f.shift=f.shift; simp
    · exact one_mul _
  mul_one f := by
    ext : 1
    · change f.shift+val f.slope*0=f.shift; simp
    · exact mul_one _
  mul_assoc f g h := by
    ext : 1
    · change f.shift+val f.slope*g.shift+val (f.slope*g.slope)*h.shift =
        f.shift+val f.slope*(g.shift+val g.slope*h.shift)
      simp [val,mul_add,add_assoc,mul_assoc]
    · exact mul_assoc _ _ _
  inv_mul_cancel f := by
    ext : 1
    · change -val (f.slope⁻¹)*f.shift+val (f.slope⁻¹)*f.shift=0; simp
    · exact inv_mul_cancel _

noncomputable instance [NeZero p] : Fintype (Aff p U) := by
  classical
  exact Fintype.ofEquiv (ZMod p × U) ⟨fun x => ⟨x.1,x.2⟩,fun f => (f.shift,f.slope),
    fun _ => rfl,fun _ => rfl⟩

private def fixPoint (t:ZMod p) : U →* Aff p U where
  toFun u := ⟨t-val u*t,u⟩
  map_one' := by
    ext : 1
    · change t-1*t=0; simp
    · rfl
  map_mul' u v := by
    ext : 1
    · change t-val (u*v)*t = t-val u*t+val u*(t-val v*t)
      simp only [val,Subgroup.coe_mul,Units.val_mul]
      ring
    · rfl

private theorem fix_inj (t:ZMod p) : Function.Injective (fixPoint (U:=U) t) :=
  fun _ _ h => congrArg Aff.slope h

private theorem disjoint_fix (f:Aff p U) (ha:f∈(fixPoint 0).range) (hb:f∈(fixPoint 1).range) : f=1 := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,h⟩ := hb
  have e : v=u := congrArg Aff.slope h
  subst v
  have shift := congrArg Aff.shift h
  change 1-val u*1=0-val u*0 at shift
  have oneval : val u=1 := by simpa using (sub_eq_zero.mp (by simpa using shift : 1-val u=0)).symm
  have eq : u=1 := Subtype.ext (Units.ext oneval)
  rw [eq,map_one]

theorem exists_group (p:Nat) (hp:p.Prime) (h3:p%3=1) :
    ∃ (G:Type) (_:Group G) (_:Fintype G) (A B:Subgroup G),
      Fintype.card G=3*p ∧ Nat.card A=3 ∧ Nat.card B=3 ∧ (∀ g∈A,g∈B → g=1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have dv : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 dv
  let U := Subgroup.zpowers u
  have hU : Nat.card U=3 := (Nat.card_zpowers u).trans hu
  let G := Aff p U
  let A := (fixPoint (U:=U) 0).range
  let B := (fixPoint (U:=U) 1).range
  refine ⟨G,inferInstance,inferInstance,A,B,?_,?_,?_,disjoint_fix⟩
  · have e : G ≃ (ZMod p × U) := ⟨fun f => (f.shift,f.slope),fun x => ⟨x.1,x.2⟩,
      fun _ => rfl,fun _ => rfl⟩
    rw [Fintype.card_congr e,Fintype.card_prod,ZMod.card,←Nat.card_eq_fintype_card,hU,Nat.mul_comm]
  · exact (Nat.card_congr (MonoidHom.ofInjective (fix_inj (U:=U) 0)).toEquiv.symm).trans hU
  · exact (Nat.card_congr (MonoidHom.ofInjective (fix_inj (U:=U) 1)).toEquiv.symm).trans hU

#print axioms exists_group
end AffineThrees
end TriangleRegular
