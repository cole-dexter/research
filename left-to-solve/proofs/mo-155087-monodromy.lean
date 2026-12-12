import Mathlib

/-!
# Prime-degree monodromy of eta quotients

Credit @cole-dexter and GPT-6 via Codex

Companion to the argument for MathOverflow 155087
https://mathoverflow.net/questions/155087

This file proves finite group and ramification results. It does not construct
modular curves, compute their genera, or identify their analytic monodromy.
The accompanying note explains how those inputs give the stated hypotheses.
-/

namespace EtaMonodromy

open MulAction Equiv
open scoped Pointwise

section FixedPoints

variable {G X : Type*} [Group G] [MulAction G X]

/-- A nontrivial solvable group has a nontrivial abelian normal subgroup.
Use the last nontrivial term of its derived series. -/
private lemma lastDerived [Group.IsSolvable G] [Nontrivial G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  classical
  have h : ∃ n, derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  have hmin := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he, derivedSeries_zero] at hmin
    exact (top_ne_bot hmin).elim
  | succ n =>
    rw [he, derivedSeries_succ] at hmin
    exact ⟨derivedSeries G n, inferInstance, Nat.find_min h (by omega),
      Subgroup.commutator_self_eq_bot_iff.mp hmin⟩

/-- In a transitive abelian action, two elements agreeing at one point
agree everywhere. -/
private lemma agreeEverywhere [IsMulCommutative G] [IsPretransitive G X]
    (a b : G) (x : X) (hx : a • x = b • x) (y : X) : a • y = b • y := by
  obtain ⟨c, rfl⟩ := exists_smul_eq G x y
  rw [← mul_smul, mul_comm' a c, mul_smul, hx, ← mul_smul, mul_comm' c b, mul_smul]

/-- If an abelian normal subgroup acts transitively, the fixed set of any
element is a block for the subgroup. A translation carrying one fixed point
to another agrees there with its conjugate, so they agree everywhere. -/
private lemma fixedBlock (A : Subgroup G) [hA : A.Normal]
    [IsMulCommutative A] [IsPretransitive A X] (g : G) :
    IsBlock A {x : X | g • x = x} := by
  rw [isBlock_iff_smul_eq_of_mem]
  intro a x hx hax
  change g • x = x at hx
  change g • ((a : G) • x) = (a : G) • x at hax
  let b : A := ⟨g * (a : G) * g⁻¹, hA.conj_mem a a.property g⟩
  have hbx : b • x = a • x := by
    change (g * (a : G) * g⁻¹) • x = (a : G) • x
    rw [mul_smul, show g⁻¹ • x = x from inv_smul_eq_iff.mpr hx.symm, mul_smul, hax]
  have comm (y : X) : g • (a • y) = a • (g • y) := by
    rw [← agreeEverywhere b a x hbx (g • y)]
    change g • ((a : G) • y) = (g * (a : G) * g⁻¹) • (g • y)
    rw [mul_smul, inv_smul_smul, mul_smul]
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change g • (a⁻¹ • y) = a⁻¹ • y ↔ g • y = y
  rw [← smul_left_cancel_iff a, ← comm, smul_inv_smul]

/-- A nontrivial normal subgroup of a faithful primitive group is transitive. -/
private lemma normal_transitive [FaithfulSMul G X] [IsPreprimitive G X]
    (A : Subgroup G) [A.Normal] (ha : A ≠ ⊥) : IsPretransitive A X := by
  have hfix : fixedPoints A X ≠ Set.univ := by
    intro hall
    apply ha
    refine A.eq_bot_iff_forall.mpr fun a h => FaithfulSMul.eq_of_smul_eq_smul (α := X) ?_
    intro x
    rw [one_smul]
    exact Set.eq_univ_iff_forall.mp hall x ⟨a, h⟩
  exact IsQuasiPreprimitive.isPretransitive_of_normal hfix

/-- A nonidentity element in a faithful solvable transitive action of prime
degree has at most one fixed point. -/
theorem fixed_subsingleton [FaithfulSMul G X] [IsPretransitive G X]
    [Group.IsSolvable G] (hp : Nat.Prime (Nat.card X)) (g : G) (hg : g ≠ 1) :
    {x : X | g • x = x}.Subsingleton := by
  have : Nontrivial G := ⟨g, 1, hg⟩
  have : IsPreprimitive G X := IsPreprimitive.of_prime_card hp
  obtain ⟨A, hn, ha, hc⟩ := lastDerived (G := G)
  have : IsPretransitive A X := normal_transitive A ha
  have : IsPreprimitive A X := IsPreprimitive.of_prime_card hp
  refine (fixedBlock (X := X) A g).subsingleton_or_eq_univ.resolve_right ?_
  intro hall
  apply hg
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  exact Set.eq_univ_iff_forall.mp hall x

end FixedPoints

section Ramification

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The permutation index is the sum of the cycle lengths minus one per
cycle. Mathlib's cycle type omits fixed points, which contribute zero. -/
def defect (σ : Perm X) : ℕ := σ.support.card - σ.cycleType.card

/-- Every nontrivial cycle has length at least two. -/
lemma support_le_twice_defect (σ : Perm X) : σ.support.card ≤ 2 * defect σ := by
  have h := Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 2)
    (fun _ hm => Perm.two_le_of_mem_cycleType hm)
  rw [Perm.sum_cycleType, smul_eq_mul] at h
  unfold defect
  omega

/-- Every nontrivial branch permutation of a solvable prime-degree cover
contributes at least half the degree minus one half to ramification. -/
theorem degree_le_twice_defect_add_one (H : Subgroup (Perm X))
    [IsPretransitive H X] [Group.IsSolvable H] (hp : Nat.Prime (Fintype.card X))
    (σ : H) (hne : σ ≠ 1) :
    Fintype.card X ≤ 2 * defect σ.val + 1 := by
  have hs : (Function.fixedPoints σ.val).Subsingleton :=
    fixed_subsingleton (X := X) (by simpa [Nat.card_eq_fintype_card] using hp) σ hne
  have hcard := Fintype.card_le_one_iff_subsingleton.mpr hs.coe_sort
  rw [Perm.card_fixedPoints, Perm.sum_cycleType] at hcard
  have h := support_le_twice_defect σ.val
  omega

/-- Two totally ramified fibers leave exactly twice the genus to be
distributed among the remaining branch permutations. If this is positive
but too small for one nontrivial element, even the group acting through this
representation cannot be solvable. -/
theorem ramification_obstruction {G ι : Type*} [Group G] [Fintype ι]
    (ρ : G →* Perm X) [IsPretransitive ρ.range X]
    (hp : Nat.Prime (Fintype.card X)) (genus : ℕ)
    (hpos : 0 < genus) (hsmall : 4 * genus + 1 < Fintype.card X)
    (branch : ι → G) (hram : ∑ i, defect (ρ (branch i)) = 2 * genus) :
    ¬ Group.IsSolvable G := by
  intro hsol
  have : Group.IsSolvable ρ.range := Group.isSolvable_of_surjective ρ.rangeRestrict_surjective
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, defect (ρ (branch i)) ≠ 0 by rw [hram]; omega)
  let σ : ρ.range := ρ.rangeRestrict (branch i)
  have hσ : σ ≠ 1 := by
    intro he
    have ht : ρ (branch i) = 1 := congrArg Subtype.val he
    simp [ht, defect] at hne
  have hlo : Fintype.card X ≤ 2 * defect (ρ (branch i)) + 1 :=
    degree_le_twice_defect_add_one ρ.range hp σ hσ
  have hhi : defect (ρ (branch i)) ≤ ∑ j, defect (ρ (branch j)) :=
    Finset.single_le_sum (f := fun j => defect (ρ (branch j))) (fun _ _ => Nat.zero_le _) hi
  omega

/-- A full cycle makes the action transitive. -/
lemma transitive_of_full_cycle (H : Subgroup (Perm X)) (σ : H)
    (hc : σ.val.IsCycle) (hf : σ.val.support.card = Fintype.card X) :
    IsPretransitive H X := by
  have hm (x : X) : σ.val x ≠ x :=
    Perm.mem_support.mp (by rw [Finset.eq_univ_of_card _ hf]; exact Finset.mem_univ x)
  constructor
  intro x y
  obtain ⟨i, hi⟩ := hc.exists_pow_eq (hm x) (hm y)
  exact ⟨σ ^ i, by rw [Subgroup.smul_def, H.coe_pow, Perm.smul_def, hi]⟩

/-- Specialization to the degree-eleven quotient of the level-529 cover.
The two indicated cycles are monodromy around zero and infinity on the
eleven sheets of the level-23 intermediate cover. The last equality is
Riemann–Hurwitz with genus two, written without natural subtraction. -/
theorem level23_obstruction {G ι : Type*} [Group G] [Fintype ι]
    (ρ : G →* Perm (Fin 11))
    (zero infinity : G) (branch : ι → G)
    (hz : (ρ zero).IsCycle) (hz' : (ρ zero).support.card = 11)
    (hi : (ρ infinity).IsCycle) (hi' : (ρ infinity).support.card = 11)
    (hRH : defect (ρ zero) + defect (ρ infinity) + ∑ i, defect (ρ (branch i)) + 2 =
      2 * 11 + 2 * 2) : ¬ Group.IsSolvable G := by
  have : IsPretransitive ρ.range (Fin 11) :=
    transitive_of_full_cycle ρ.range (ρ.rangeRestrict zero) hz (by simpa using hz')
  apply ramification_obstruction ρ (by norm_num) 2 (by decide) (by norm_num) branch
  have hzero : defect (ρ zero) = 10 := by
    rw [defect, hz', Perm.card_cycleType_eq_one.mpr hz]
  have hinf : defect (ρ infinity) = 10 := by
    rw [defect, hi', Perm.card_cycleType_eq_one.mpr hi]
  omega

end Ramification

section Affine

variable {K : Type*} [Field K] (G : Subgroup (Perm K))

/-- The elements of a permutation group which act by translations. -/
private def shifts : Subgroup G where
  carrier := {g | ∃ b : K, ∀ x : K, g • x = x + b}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b + a, fun x => by rw [mul_smul, hb, ha, add_assoc]⟩
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨-a, fun x => ?_⟩
    apply smul_left_cancel g
    rw [smul_inv_smul, ha, neg_add_cancel_right]

private lemma shifts_commute : ⁅shifts G, shifts G⁆ = ⊥ := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  rintro a ⟨u, hu⟩ b ⟨v, hv⟩
  apply FaithfulSMul.eq_of_smul_eq_smul (α := K)
  intro x
  rw [mul_smul, mul_smul, hu, hv, hu, hv]
  ring

/-- The commutator of two affine permutations is a translation. Hence
the derived series of every such permutation group terminates in two steps. -/
theorem affine_solvable
    (haff : ∀ g : G, ∃ a b : K, ∀ x : K, g • x = a * x + b) :
    Group.IsSolvable G := by
  have hsub : derivedSeries G 1 ≤ shifts G := by
    rw [derivedSeries_succ, Subgroup.commutator_le]
    intro g _ h _
    obtain ⟨a, b, hg⟩ := haff g
    obtain ⟨c, d, hh⟩ := haff h
    refine ⟨a * d + b - (c * b + d), fun x => ?_⟩
    have swap (y : K) : g • (h • y) = h • (g • y) + (a * d + b - (c * b + d)) := by
      rw [hg, hh, hh, hg]
      ring
    rw [commutatorElement_def, mul_smul, mul_smul, mul_smul, swap,
      smul_inv_smul, smul_inv_smul]
  refine ⟨2, ?_⟩
  rw [derivedSeries_succ]
  exact le_bot_iff.mp ((Subgroup.commutator_mono hsub hsub).trans (shifts_commute G).le)

/-- If every element conjugates the unit shift to a translation, then
every element is affine. This is the normalizer argument over a prime field. -/
theorem normalizer_solvable {p : ℕ} [Fact p.Prime] (H : Subgroup (Perm (ZMod p)))
    (hnorm : ∀ g : H, ∃ t : ZMod p, ∀ x : ZMod p, g • (x + 1) = g • x + t) :
    Group.IsSolvable H := by
  apply affine_solvable
  intro g
  obtain ⟨t, ht⟩ := hnorm g
  refine ⟨t, g • (0 : ZMod p), fun x => ?_⟩
  have hn (n : ℕ) : g • (n : ZMod p) = t * (n : ZMod p) + g • (0 : ZMod p) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ht, ih]; ring
  simpa using hn x.val

/-- An overgroup normalizing an affine group containing a unit shift is
solvable. The conjugates of the shift have no fixed points. Among affine
permutations of a field, all fixed-point-free elements are translations. -/
theorem arithmetic_solvable {p : ℕ} [Fact p.Prime] (H : Subgroup (Perm (ZMod p)))
    (M : Subgroup H) [hn : M.Normal]
    (haff : ∀ g : M, ∃ a b : ZMod p, ∀ x : ZMod p, g • x = a * x + b)
    (hshift : ∃ t : M, ∀ x : ZMod p, t • x = x + 1) :
    Group.IsSolvable H := by
  obtain ⟨t, ht⟩ := hshift
  apply normalizer_solvable
  intro g
  let σ : M := ⟨g * t.val * g⁻¹, hn.conj_mem t t.property g⟩
  obtain ⟨a, b, hab⟩ := haff σ
  have conjugate (y : ZMod p) : σ • y = g • ((g⁻¹ • y) + 1) := by
    change (g * t.val * g⁻¹) • y = _
    rw [mul_smul, mul_smul, ← ht]
    rfl
  have free (y : ZMod p) : σ • y ≠ y := by
    rw [conjugate]
    intro fixed
    have := smul_left_cancel g (fixed.trans (smul_inv_smul g y).symm)
    simp at this
  have ha : a = 1 := by
    by_contra he
    apply free (b / (1 - a))
    rw [hab]
    have hne := sub_ne_zero.mpr (Ne.symm he)
    field_simp
    ring
  refine ⟨b, fun x => ?_⟩
  have he := hab (g • x)
  rw [conjugate, inv_smul_smul, ha, one_mul] at he
  exact he

end Affine

section Sextic

/-- A transitive permutation group on six letters with a five-cycle
cannot be solvable. A last nontrivial derived subgroup would be regular
of order six, and all five nonidentity elements would be conjugate. -/
theorem sextic_obstruction {X : Type*} [Fintype X] [DecidableEq X]
    (h6 : Fintype.card X = 6) (H : Subgroup (Perm X)) [IsPretransitive H X]
    (σ : H) (hc : σ.val.IsCycle) (h5 : σ.val.support.card = 5) :
    ¬ Group.IsSolvable H := by
  intro hsol
  have card : Fintype.card (Function.fixedPoints σ.val) = 1 := by
    rw [Perm.card_fixedPoints, Perm.sum_cycleType, h5, h6]
  obtain ⟨⟨x, hx⟩, only⟩ := Fintype.card_eq_one_iff.mp card
  have moved {a : X} (h : a ≠ x) : σ.val a ≠ a :=
    fun he => h (congrArg Subtype.val (only ⟨a, he⟩))
  have shift {a b : X} (ha : a ≠ x) (hb : b ≠ x) :
      ∃ g : H, g • x = x ∧ g • a = b := by
    obtain ⟨n, hn⟩ := hc.exists_pow_eq (moved ha) (moved hb)
    refine ⟨σ ^ n, ?_, by rw [Subgroup.smul_def, H.coe_pow, Perm.smul_def, hn]⟩
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih]; exact hx
  have : IsPreprimitive H X := by
    apply IsPreprimitive.of_isTrivialBlock_base x
    intro B hxB hB
    by_cases he : ∀ y ∈ B, y = x
    · exact .inl (fun _ ha _ hb => (he _ ha).trans (he _ hb).symm)
    push Not at he
    obtain ⟨a, haB, ha⟩ := he
    right
    apply Set.eq_univ_iff_forall.mpr
    intro b
    by_cases hb : b = x
    · exact hb.symm ▸ hxB
    obtain ⟨g, hg, he⟩ := shift ha hb
    have hgb : g • B = B := hB.smul_eq_of_mem hxB (hg.symm ▸ hxB)
    rw [← hgb]
    exact Set.mem_smul_set.mpr ⟨a, haB, he⟩
  have : Nontrivial H := ⟨σ, 1, fun he => hc.ne_one (congrArg Subtype.val he)⟩
  obtain ⟨A, hn, ha, hcA⟩ := lastDerived (G := H)
  have : IsPretransitive A X := normal_transitive A ha
  have inj : Function.Injective (fun a : A => a • x) :=
    fun a b he => FaithfulSMul.eq_of_smul_eq_smul (agreeEverywhere a b x he)
  have size : Nat.card A = 6 := by
    rw [Nat.card_eq_of_bijective (fun a : A => a • x) ⟨inj, fun y => exists_smul_eq A x y⟩,
      Nat.card_eq_fintype_card, h6]
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := A) 2 (by rw [size]; decide)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := A) 3 (by rw [size]; decide)
  have moves (c : A) (h : orderOf c ≠ 1) : c • x ≠ x :=
    fun he => h (orderOf_eq_one_iff.mpr (inj (show c • x = (1 : A) • x by simp [he])))
  obtain ⟨g, hg, hab⟩ := shift (moves a (by omega)) (moves b (by omega))
  let c : A := ⟨g * a.val * g⁻¹, hn.conj_mem a a.property g⟩
  have hcb : c = b := by
    apply inj
    change (g * a.val * g⁻¹) • x = b • x
    rw [mul_smul, show g⁻¹ • x = x from inv_smul_eq_iff.mpr hg.symm, mul_smul]
    exact hab
  have hpow : c ^ 2 = 1 := by
    apply Subtype.ext
    rw [A.coe_pow]
    change (g * a.val * g⁻¹) ^ 2 = 1
    rw [conj_pow, ← A.coe_pow, ← ha, pow_orderOf_eq_one]
    simp
  rw [hcb] at hpow
  have hdiv := orderOf_dvd_of_pow_eq_one hpow
  rw [hb] at hdiv
  exact (by decide : ¬ 3 ∣ 2) hdiv

/-- The factorizations in the accompanying note yield a six-cycle and
a five-cycle, without any need to identify the whole Galois group. -/
theorem six_five_obstruction (H : Subgroup (Perm (Fin 6))) (s t : H)
    (hs : s.val.IsCycle) (hs' : s.val.support.card = 6)
    (ht : t.val.IsCycle) (ht' : t.val.support.card = 5) : ¬ Group.IsSolvable H := by
  have : IsPretransitive H (Fin 6) := transitive_of_full_cycle H s hs (by simpa using hs')
  exact sextic_obstruction (Fintype.card_fin 6) H t ht ht'

end Sextic
section Congruence

open CongruenceSubgroup MatrixGroups

variable {p : ℕ} [Fact p.Prime]

/-- The lower-left entry divided by the level, then reduced modulo the level. -/
private def lower (A : Gamma0 p) : ZMod p := ((A.val 1 0 / (p : ℤ) : ℤ) : ZMod p)

omit [Fact p.Prime] in
private lemma divide_entry (A : Gamma0 p) :
    (p : ℤ) * (A.val 1 0 / (p : ℤ)) = A.val 1 0 :=
  Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp A.property))

private lemma lower_mul (A B : Gamma0 p) :
    lower (A * B) = lower A * (B.val 0 0 : ZMod p) + Gamma0Map p A * lower B := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have he : ((A * B).val 1 0 : ℤ) / p =
      (A.val 1 0 / p) * B.val 0 0 + A.val 1 1 * (B.val 1 0 / p) := by
    apply mul_left_cancel₀ hp
    rw [divide_entry, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      (Matrix.two_mul_expl A.val.1 B.val.1).2.2.1]
    linear_combination -B.val 0 0 * divide_entry A - A.val 1 1 * divide_entry B
  unfold lower
  rw [he, Int.cast_add, Int.cast_mul, Int.cast_mul]
  rfl

private lemma diagonal (A : Gamma0 p) :
    (A.val 0 0 : ZMod p) * Gamma0Map p A = 1 := by
  have h := congrArg (fun n : ℤ => (n : ZMod p)) A.val.det_coe
  rw [Matrix.det_fin_two] at h
  change (A.val 0 0 : ZMod p) * (A.val 1 1 : ZMod p) = 1
  simpa [Gamma0_mem.mp A.property] using h

/-- Fractional linear action on the lifts of the line spanned by (1,0)
modulo p. We write each lift as the line of (1, pz) modulo p². -/
private def transform (A : Gamma0 p) (z : ZMod p) : ZMod p :=
  (lower A + Gamma0Map p A * z) * Gamma0Map p A

private lemma transform_one (z : ZMod p) : transform 1 z = z := by
  simp [transform, lower]

private lemma transform_mul (A B : Gamma0 p) (z : ZMod p) :
    transform (A * B) z = transform A (transform B z) := by
  unfold transform
  rw [lower_mul, map_mul]
  linear_combination lower A * Gamma0Map p A * diagonal B

/-- The permutation representation with point stabilizer Γ₀(p²). -/
def levelAction (p : ℕ) [Fact p.Prime] : Gamma0 p →* Perm (ZMod p) where
  toFun A := {
    toFun := transform A
    invFun := transform A⁻¹
    left_inv := fun z => by rw [← transform_mul, inv_mul_cancel, transform_one]
    right_inv := fun z => by rw [← transform_mul, mul_inv_cancel, transform_one]
  }
  map_one' := by ext z; exact transform_one z
  map_mul' A B := by ext z; exact transform_mul A B z

theorem levelAction_stabilizer (A : Gamma0 p) :
    levelAction p A 0 = 0 ↔ A.val ∈ Gamma0 (p ^ 2) := by
  have hd : Gamma0Map p A ≠ 0 := right_ne_zero_of_mul_eq_one (diagonal A)
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  change (lower A + Gamma0Map p A * 0) * Gamma0Map p A = 0 ↔ _
  rw [mul_zero, add_zero, mul_eq_zero, or_iff_left hd, lower,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow, sq]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [mul_assoc, ← hk, divide_entry]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ hp (by rw [divide_entry, ← mul_assoc, hk])⟩

theorem levelAction_translation (z : ZMod p) :
    ∃ A : Gamma0 p, ∀ x : ZMod p, levelAction p A x = x + z := by
  let B : SL(2, ℤ) := ⟨!![1, 0; (p : ℤ) * z.val, 1], by simp [Matrix.det_fin_two]⟩
  have hB : B ∈ Gamma0 p := by rw [Gamma0_mem]; simp [B]
  let A : Gamma0 p := ⟨B, hB⟩
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hc : lower A = z := by
    change (((p : ℤ) * (z.val : ℤ) / (p : ℤ) : ℤ) : ZMod p) = z
    rw [Int.mul_ediv_cancel_left _ hp, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hd : Gamma0Map p A = 1 := by change ((1 : ℤ) : ZMod p) = 1; simp
  refine ⟨A, fun x => ?_⟩
  change transform A x = _
  rw [transform, hc, hd, one_mul, mul_one, add_comm]

theorem levelAction_transitive (p : ℕ) [Fact p.Prime] :
    IsPretransitive (levelAction p).range (ZMod p) := by
  constructor
  intro x y
  obtain ⟨A, ha⟩ := levelAction_translation (y - x)
  exact ⟨(levelAction p).rangeRestrict A,
    show levelAction p A x = y by rw [ha]; ring⟩

theorem levelAction_solvable (p : ℕ) [Fact p.Prime] :
    Group.IsSolvable (levelAction p).range := by
  apply affine_solvable
  rintro ⟨g, A, rfl⟩
  refine ⟨Gamma0Map p A ^ 2, lower A * Gamma0Map p A, fun x => ?_⟩
  change transform A x = _
  unfold transform
  ring

/-- Every permutation overgroup in which the image of Γ₀(p) is normal is
itself solvable. This accounts for possible extensions of the constants. -/
theorem arithmetic_levelAction_solvable (H : Subgroup (Perm (ZMod p)))
    (M : Subgroup H) [M.Normal] (hm : M.map H.subtype = (levelAction p).range) :
    Group.IsSolvable H := by
  apply arithmetic_solvable H M
  · intro g
    have hg : g.val.val ∈ (levelAction p).range := by
      rw [← hm]
      exact ⟨g.val, g.property, rfl⟩
    obtain ⟨A, hA⟩ := hg
    refine ⟨Gamma0Map p A ^ 2, lower A * Gamma0Map p A, fun x => ?_⟩
    change g.val.val x = _
    rw [← hA]
    change transform A x = _
    unfold transform
    ring
  · obtain ⟨A, hA⟩ := levelAction_translation (1 : ZMod p)
    have ht : levelAction p A ∈ M.map H.subtype := by
      rw [hm]
      exact ⟨A, rfl⟩
    obtain ⟨g, hg, he⟩ := ht
    refine ⟨⟨g, hg⟩, fun x => ?_⟩
    change g.val = levelAction p A at he
    change g.val x = _
    rw [he, hA]

end Congruence
end EtaMonodromy
