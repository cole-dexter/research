/- Cole Dexter and GPT 6.2 Astra. Scheduling constructions and bounds from
   Miller–Valkov–Abel, doi:10.3390/sym18020269. Run the adjacent check.sh. -/
import ScheduleMoments

/-! Incidence counting in an almost-uniform social-golfer schedule. -/

namespace AlmostUniformSocialGolfer

abbrev Player (q h : ℕ) := Fin (q^2-h)
abbrev Round (q : ℕ) := Fin (q+1)
abbrev Group (q : ℕ) := Fin q

/-- Each player occupies one group in each round. Full groups have q members,
short groups have q−1, and no two distinct players share a group twice. -/
structure Schedule (q h : ℕ) where
  groupOf : Round q → Player q h → Group q
  full : Round q → Finset (Group q)
  full_count (r) : (full r).card = q-h
  size (r g) : (Finset.univ.filter (fun x => groupOf r x = g)).card =
    if g ∈ full r then q else q-1
  no_repeat {r s x y} : r ≠ s → groupOf r x = groupOf r y →
    groupOf s x = groupOf s y → x = y

namespace Schedule

variable {q h : ℕ} (S : Schedule q h)

def block (r : Round q) (g : Group q) : Finset (Player q h) :=
  Finset.univ.filter (fun x => S.groupOf r x = g)

@[simp] theorem mem_block {r g x} : x ∈ S.block r g ↔ S.groupOf r x = g := by simp [block]

/-- Number of rounds in which a player belongs to a full group. -/
def appearances (x : Player q h) : ℕ := ∑ r, if S.groupOf r x ∈ S.full r then 1 else 0

theorem full_meets {r s : Round q} (neq : r ≠ s) (g : Group q)
    (hg : g ∈ S.full r) (a : Group q) : ((S.block r g) ∩ (S.block s a)).card = 1 := by
  let f : {x // x ∈ S.block r g} → Group q := fun x => S.groupOf s x.val
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    constructor
    · intro x y eq
      apply Subtype.ext
      exact S.no_repeat neq ((S.mem_block.mp x.property).trans (S.mem_block.mp y.property).symm) eq
    · rw [Fintype.card_coe, Fintype.card_fin]
      change (Finset.univ.filter _).card = q
      rw [S.size, if_pos hg]
  obtain ⟨x,hx⟩ := bij.surjective a
  apply Finset.card_eq_one.mpr
  refine ⟨x.val, ?_⟩
  ext y
  simp only [Finset.mem_inter, mem_block, Finset.mem_singleton]
  constructor
  · rintro ⟨hy,hy'⟩
    exact S.no_repeat neq (hy.trans (S.mem_block.mp x.property).symm) (hy'.trans hx.symm)
  · rintro rfl
    exact ⟨S.mem_block.mp x.property, hx⟩

/-- Sum any weight over the members of every full group. -/
theorem weighted (w : Player q h → ℕ) :
    ∑ x, S.appearances x * w x = ∑ r, ∑ g ∈ S.full r, ∑ x ∈ S.block r g, w x := by
  simp only [appearances, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [block, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

theorem first_moment :
    ∑ x, S.appearances x = q*(q+1)*(q-h) := by
  have eq := S.weighted (fun _ => 1)
  simp only [mul_one, Finset.sum_const, smul_eq_mul, mul_one] at eq
  rw [eq]
  calc
    _ = ∑ r, ∑ _g ∈ S.full r, q := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_congr rfl (fun g hg => (S.size r g).trans (if_pos hg))
    _ = _ := by simp [S.full_count]; ring

private theorem sum_block (r : Round q) (a : Group q) :
    ∑ x ∈ S.block r a, S.appearances x =
      (if a ∈ S.full r then q else 0) + q*(q-h) := by
  have eq := S.weighted (fun x => if x ∈ S.block r a then 1 else 0)
  have left : (∑ x, S.appearances x * (if x ∈ S.block r a then 1 else 0)) =
      ∑ x ∈ S.block r a, S.appearances x := by
    simp only [mul_ite, mul_one, mul_zero]
    exact (Finset.sum_filter _ _).symm.trans (by simp [block])
  rw [left] at eq
  have per (s : Round q) : (∑ g ∈ S.full s,
      ∑ x ∈ S.block s g, if x ∈ S.block r a then 1 else 0) =
      if s = r then (if a ∈ S.full r then q else 0) else q-h := by
    have each (g : Group q) : (∑ x ∈ S.block s g, if x ∈ S.block r a then 1 else 0) =
        (S.block s g ∩ S.block r a).card := by
      rw [← Finset.card_filter]
      congr 1
    simp_rw [each]
    by_cases he : s=r
    · subst s
      rw [if_pos rfl]
      have diag (g : Group q) (hg : g ∈ S.full r) :
          (S.block r g ∩ S.block r a).card = if a=g then q else 0 := by
        by_cases ge : a=g
        · subst a
          simp [block,S.size,hg]
        · rw [if_neg ge]
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          simp only [Finset.mem_inter, mem_block] at hx
          exact ge (hx.2.symm.trans hx.1)
      calc
        _ = ∑ g ∈ S.full r, if a=g then q else 0 := Finset.sum_congr rfl diag
        _ = _ := Finset.sum_ite_eq _ _ _
    · rw [if_neg he]
      calc
        _ = ∑ _g ∈ S.full s, 1 := Finset.sum_congr rfl (fun g hg => S.full_meets he g hg a)
        _ = _ := by simp [S.full_count]
  rw [eq]
  simp_rw [per]
  rw [Finset.sum_ite]
  simp [Finset.filter_ne', Finset.filter_eq']

theorem second_moment :
    ∑ x, S.appearances x*(S.appearances x-1) = q*(q+1)*(q-h)^2 := by
  have eq := S.weighted S.appearances
  simp_rw [S.sum_block] at eq
  have clean : (∑ r, ∑ a ∈ S.full r, ((if a ∈ S.full r then q else 0) + q*(q-h))) =
      (q+1)*(q-h)*(q+q*(q-h)) := by
    calc
      _ = ∑ r, ∑ _a ∈ S.full r, (q + q*(q-h)) := by
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_congr rfl (fun a ha => by rw [if_pos ha])
      _ = _ := by simp [S.full_count, Nat.mul_assoc]
  rw [clean] at eq
  have dec (a : ℕ) : a*(a-1)+a = a*a := by
    cases a with
    | zero => decide
    | succ a => simp; ring
  have plus : (∑ x, S.appearances x*(S.appearances x-1)) + ∑ x, S.appearances x =
      ∑ x, S.appearances x*S.appearances x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => dec _)
  rw [eq, S.first_moment] at plus
  nlinarith only [plus]

/-- A short group meets all q(q−h) full groups from the other rounds. -/
theorem short_moment (r : Round q) (a : Group q) (ha : a ∉ S.full r) :
    ∑ x ∈ S.block r a, S.appearances x = q*(q-h) := by simp [S.sum_block, ha]

/-- The opponents of a fixed player in different rounds are disjoint. -/
theorem appearances_bound (hq : 2 ≤ q) (hh : h ≤ q) (x : Player q h) :
    S.appearances x ≤ q+1-h := by
  let others (r : Round q) := (S.block r (S.groupOf r x)).erase x
  have dis : ((Finset.univ : Finset (Round q)) : Set (Round q)).PairwiseDisjoint others := by
    intro r _ s _ hrs
    apply Finset.disjoint_left.mpr
    intro y hy hs
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hy
    obtain ⟨_,hs'⟩ := Finset.mem_erase.mp hs
    exact hne (S.no_repeat hrs (S.mem_block.mp hr) (S.mem_block.mp hs'))
  have incl : Finset.univ.biUnion others ⊆ Finset.univ.erase x := by
    intro y hy
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1, Finset.mem_univ _⟩
  have cap := Finset.card_le_card incl
  rw [Finset.card_biUnion dis] at cap
  have cap' : (∑ r, (others r).card) ≤ q^2-h-1 := by
    simpa [Finset.card_erase_of_mem] using cap
  have each (r : Round q) : (others r).card+1 =
      q-1 + (if S.groupOf r x ∈ S.full r then 1 else 0) := by
    rw [Finset.card_erase_add_one (S.mem_block.mpr rfl)]
    change (Finset.univ.filter _).card = _
    rw [S.size]
    split_ifs <;> omega
  have count := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => each r)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at count
  change (∑ r, (others r).card) + (q+1) = (q+1)*(q-1) + S.appearances x at count
  have square : (q+1)*(q-1)+1=q^2 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    rw [hd]
    simp
    ring
  have population : h+1 ≤ q^2 := by nlinarith
  omega

/-- Every player has zero full-group appearances or the maximum possible. -/
theorem appearance_extremes (hq : 2 ≤ q) (hh : h ≤ q) (x : Player q h) :
    S.appearances x = 0 ∨ S.appearances x = q+1-h := by
  have param : q+1-h = (q-h)+1 := by omega
  rw [param]
  exact moment_extremes S.appearances q (q-h)
    (fun y => param ▸ S.appearances_bound hq hh y) S.first_moment S.second_moment x

/-- Count the players of any short group who ever appear in a full group. -/
theorem short_active_count (hq : 2 ≤ q) (hh : h ≤ q) (r : Round q) (a : Group q)
    (ha : a ∉ S.full r) :
    ((S.block r a).filter (fun x => S.appearances x ≠ 0)).card * (q+1-h) = q*(q-h) := by
  rw [← S.short_moment r a ha, Finset.card_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rcases S.appearance_extremes hq hh x with hz | hmax
  · simp [hz]
  · have hp : q+1-h ≠ 0 := by omega
    simp [hmax, hp]

include S in
/-- The divisibility obstruction follows directly from a partition schedule
    with no repeated pairs, without assuming any moment or incidence identity. -/
theorem necessary_divisibility (hq : 2 ≤ q) (hp : 0 < h) (hh : h ≤ q) :
    q+1-h ∣ q := by
  let r : Round q := 0
  have ex : ∃ a : Group q, a ∉ S.full r := by
    by_contra! all
    have eq : S.full r = Finset.univ := Finset.eq_univ_of_forall all
    have card := S.full_count r
    rw [eq,Finset.card_univ,Fintype.card_fin] at card
    omega
  obtain ⟨a,ha⟩ := ex
  exact divides_of_schedule_moments hh S.appearances (S.block r a)
    (S.appearances_bound hq hh) S.first_moment S.second_moment (S.short_moment r a ha)

end Schedule

/-- In any putative five-round schedule on thirteen players, each short group
    has exactly two players who also occur in a full group, and one who never does. -/
theorem thirteen_short_profile (S : Schedule 4 3) (r : Round 4) (a : Group 4)
    (ha : a ∉ S.full r) :
    ((S.block r a).filter (fun x => S.appearances x ≠ 0)).card = 2 ∧
    ((S.block r a).filter (fun x => S.appearances x = 0)).card = 1 := by
  have active := S.short_active_count (by decide) (by decide) r a ha
  have size : (S.block r a).card = 3 := (S.size r a).trans (if_neg ha)
  have total := Finset.card_filter_add_card_filter_not
    (s := S.block r a) (fun x => S.appearances x = 0)
  change ((S.block r a).filter (fun x => S.appearances x ≠ 0)).card * 2 = 4 at active
  have counts (i j : ℕ) (hi : i*2=4) (ht : j+i=3) : i=2 ∧ j=1 := by omega
  exact counts _ _ active (total.trans size)

/-- Six rounds on 22 players, each partitioned into three groups of four
    and two groups of five, cannot avoid a repeated pair. -/
theorem no_six_rounds_on_twenty_two : IsEmpty (Schedule 5 3) :=
  ⟨fun S => by have h := S.necessary_divisibility (by decide) (by decide) (by decide); norm_num at h⟩

#print axioms Schedule.necessary_divisibility
#print axioms thirteen_short_profile
#print axioms no_six_rounds_on_twenty_two

end AlmostUniformSocialGolfer
