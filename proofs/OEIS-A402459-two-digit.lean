import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
Two-digit solutions and extremal values for OEIS A402459.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
-/

namespace ExtremalBases

/-- A canonical nonempty base-b expansion of a positive integer and its shift.
The units digit is appended to the lower end at each step. The strict upper
bound ensures that adding one never creates a carry. -/
inductive Shift (b : Nat) : Nat → Nat → Prop
  | single {d : Nat} (positive : 0 < d) (room : d+1 < b) : Shift b d (d+1)
  | append {u v d : Nat} (higher : Shift b u v) (room : d+1 < b) :
      Shift b (b*u+d) (b*v+(d+1))

def Admissible (b s : Nat) : Prop := ∃ x y : Nat, s = x*x ∧ Shift b s (y*y)

def Minimum (b s : Nat) : Prop := Admissible b s ∧ ∀ k, Admissible b k → s ≤ k

theorem Shift.positive {b s v : Nat} (h : Shift b s v) : 0 < s := by
  induction h with
  | single hp => exact hp
  | append _ hr ih =>
    have := Nat.le_mul_of_pos_right b ih
    omega

theorem Shift.oneDigit {b s v : Nat} (h : Shift b s v) (hs : s < b) : v = s+1 := by
  cases h with
  | single => rfl
  | append hp hr =>
    have := Nat.le_mul_of_pos_right b hp.positive
    omega

theorem Shift.twoDigits {b s v : Nat} (h : Shift b s v) (hs : s < b*b) :
    v = s+1 ∨ v = s+b+1 := by
  cases h with
  | single => exact Or.inl rfl
  | @append u w d hp hr =>
    have hu : u < b := by
      by_contra! h'
      have := Nat.mul_le_mul_left b h'
      omega
    have := hp.oneDigit hu
    right
    grind

private theorem square_add_one {x y : Nat} (hx : 0 < x) : x*x+1 ≠ y*y := by
  intro e
  by_cases h : y ≤ x
  · have := Nat.mul_self_le_mul_self h
    omega
  · have := Nat.mul_self_le_mul_self (show x+1 ≤ y by omega)
    grind

/-- No positive one-digit square remains square after increasing its digit. -/
theorem lower_bound {b s : Nat} (h : Admissible b s) : b ≤ s := by
  obtain ⟨x,y,rfl,hs⟩ := h
  by_contra! h'
  have hx : 0 < x := by
    have := hs.positive
    grind
  exact square_add_one hx (hs.oneDigit h').symm

/-- A base is itself the least admissible square exactly on a Pell solution. -/
theorem minimum_base_iff (b : Nat) (hb : 2 < b) :
    Minimum b b ↔ ∃ x y : Nat, b = x*x ∧ y*y = 2*b+1 := by
  have shift : Shift b b (2*b+1) := by
    have h : Shift b 1 2 := Shift.single (by decide) hb
    simpa [Nat.mul_comm b 2] using h.append (d := 0) (by omega)
  constructor
  · rintro ⟨⟨x,y,he,hs⟩, _⟩
    have hbb : b < b*b := by
      have := Nat.mul_lt_mul_of_pos_left (show 1 < b by omega) (show 0 < b by omega)
      simpa using this
    obtain h | h := hs.twoDigits hbb
    · have hx : 0 < x := by grind
      exact False.elim (square_add_one (y := y) hx (by omega))
    · exact ⟨x,y,he,by omega⟩
  · rintro ⟨x,y,hx,hy⟩
    exact ⟨⟨x,y,hx,hy ▸ shift⟩, fun _ h => lower_bound h⟩

/-- Arbitrarily large even bases attain the lower bound. Multiplication of
y+x√2 by 3+2√2 gives the next Pell solution. -/
theorem arbitrarily_large_lower (N : Nat) :
    ∃ b : Nat, N ≤ b ∧ b % 2 = 0 ∧ Minimum b b := by
  have pell (k : Nat) : ∃ x y : Nat, k+2 ≤ x ∧ x % 2 = 0 ∧ y*y = 2*x*x+1 := by
    induction k with
    | zero => exact ⟨2,3,by decide,by decide,by decide⟩
    | succ k ih =>
      obtain ⟨x,y,hx,hxe,hxy⟩ := ih
      exact ⟨2*y+3*x,3*y+4*x,by omega,by omega,by grind⟩
  obtain ⟨x,y,hx,he,hxy⟩ := pell N
  have h4 := Nat.mul_self_le_mul_self (show 2 ≤ x by omega)
  have hpos := Nat.le_mul_of_pos_right x (show 0 < x by omega)
  exact ⟨x*x, by omega, by simp [Nat.mul_mod,he],
    (minimum_base_iff _ (by omega)).2 ⟨x,y,rfl,by grind⟩⟩

/-- For every even base 2t at least four, t² has two digits and its shift is
(t+1)². Writing t = 2q + r makes its digits (q, tr). -/
theorem even_upper_witness (t : Nat) (ht : 2 ≤ t) : Admissible (2*t) (t*t) := by
  let q := t / 2
  let r := t % 2
  have hq : 0 < q := by dsimp [q]; omega
  have hq' : q+1 < 2*t := by dsimp [q]; omega
  have hsplit : t = 2*q+r := by dsimp [q,r]; omega
  have hr : r*t+1 < 2*t := by
    have : r ≤ 1 := by dsimp [r]; omega
    have := Nat.mul_le_mul_right t this
    omega
  have sh := (Shift.single hq hq').append (d := r*t) hr
  have e1 : 2*t*q+r*t = t*t := by grind
  have e2 : 2*t*(q+1)+(r*t+1) = (t+1)*(t+1) := by grind
  exact ⟨t,t+1,rfl,e1 ▸ e2 ▸ sh⟩

/-- If the successor of an even base is prime, the even-base upper
bound is attained. No smaller square can have more than two digits. -/
theorem minimum_at_prime_successor (t : Nat) (ht : 2 ≤ t) (hp : (2*t+1).Prime) :
    Minimum (2*t) (t*t) := by
  refine ⟨even_upper_witness t ht, ?_⟩
  rintro s ⟨x,y,rfl,hs⟩
  by_contra! less
  have hx : 0 < x := by have := hs.positive; grind
  have hsmall := Nat.mul_self_le_mul_self (show t ≤ 2*t by omega)
  obtain h | h := hs.twoDigits (by omega)
  · exact square_add_one hx h.symm
  · have xy : x < y := Nat.mul_self_lt_mul_self_iff.mp (by omega)
    let d := y-x
    have hd : x+d = y := by dsimp [d]; omega
    have hprod : d*(y+x) = 2*t+1 := by grind
    have hdiv : y+x ∣ 2*t+1 := ⟨d, by grind⟩
    obtain he | he := hp.eq_one_or_self_of_dvd _ hdiv
    · omega
    · have hd1 : d = 1 := Nat.eq_of_mul_eq_mul_right (show 0 < y+x by omega) (by grind)
      have xt : x = t := by omega
      subst x
      exact (Nat.lt_irrefl _ less)

/-- The minimum exists for all even bases covered by the sequence. -/
theorem even_minimum_exists (t : Nat) (ht : 2 ≤ t) :
    ∃ s, Minimum (2*t) s := by
  classical
  have h : ∃ s, Admissible (2*t) s := ⟨t*t, even_upper_witness t ht⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hs => Nat.find_min' h hs⟩

/-- The normalized term s / b² never exceeds 1/4 at an even base b. -/
theorem normalized_upper_bound {t s : Nat} (ht : 2 ≤ t) (h : Minimum (2*t) s) :
    4*s ≤ (2*t)*(2*t) := by
  have hm := h.2 _ (even_upper_witness t ht)
  have := Nat.mul_le_mul_left 4 hm
  grind

/-- Infinitely many even bases attain the normalized value 1/4 exactly. -/
theorem arbitrarily_large_upper (N : Nat) :
    ∃ b s : Nat, N ≤ b ∧ b % 2 = 0 ∧ Minimum b s ∧ 4*s = b*b := by
  obtain ⟨p,hN,hp⟩ := Nat.exists_infinite_primes (N+5)
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  let t := p/2
  have he : 2*t+1 = p := by dsimp [t]; omega
  have ht : 2 ≤ t := by omega
  exact ⟨2*t,t*t,by omega,by omega,
    minimum_at_prime_successor _ ht (he ▸ hp),by grind⟩

/-- For every denominator D the normalized term is less than 1/D at
arbitrarily large even bases (stated without division). -/
theorem normalized_arbitrarily_small (N D : Nat) :
    ∃ b s : Nat, N ≤ b ∧ b % 2 = 0 ∧ Minimum b s ∧ D*s < b*b := by
  obtain ⟨b, hb, he, hm⟩ := arbitrarily_large_lower (N+D+1)
  exact ⟨b,b,by omega,he,hm,Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩

/-- The units digit must allow an increment in the same base. -/
theorem Shift.units_room {b s v : Nat} (h : Shift b s v) : s%b+1 < b := by
  cases h with
  | single _ hr => simpa [Nat.mod_eq_of_lt (show s < b by omega)] using hr
  | @append u w d hp hr =>
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt (show d < b by omega)] using hr

/-- The finite divisor test for the root x of a possible minimum in base 2t.
A pair of positive factors is determined by a divisor u of 2t+1. -/
def FactorCandidate (t x : Nat) : Prop :=
  x ≤ t ∧ 2*t ≤ x*x ∧ x*x % (2*t)+1 < 2*t ∧
  ∃ u v : Nat, 0 < u ∧ u*v = 2*t+1 ∧ v = u+2*x

theorem candidate_iff {t x : Nat} (ht : 2 ≤ t) (hx : x ≤ t) :
    FactorCandidate t x ↔ Admissible (2*t) (x*x) := by
  constructor
  · rintro ⟨_,hlow,hr,u,v,hu,hprod,hv⟩
    let q := (x*x)/(2*t)
    let r := (x*x)%(2*t)
    have hpos : 0 < 2*t := by omega
    have hq : 0 < q := Nat.div_pos hlow hpos
    have hlt : q < t := by
      apply (Nat.div_lt_iff_lt_mul hpos).2
      have h1 := Nat.mul_self_le_mul_self hx
      have h2 := Nat.mul_lt_mul_of_pos_left (show t < 2*t by omega) (show 0 < t by omega)
      omega
    have hrepr : (2*t)*q+r = x*x := Nat.div_add_mod _ _
    have hs := (Shift.single hq (show q+1 < 2*t by omega)).append (d := r) hr
    have he : (2*t)*(q+1)+(r+1) = (u+x)*(u+x) := by grind
    exact ⟨x,u+x,rfl,hrepr ▸ he ▸ hs⟩
  · rintro ⟨w,y,hw,hs⟩
    have hxpos : 0 < x := by have := hs.positive; grind
    have hb := lower_bound (show Admissible (2*t) (x*x) from ⟨x,y,rfl,hs⟩)
    refine ⟨hx,hb,hs.units_room,?_⟩
    have hlt := Nat.mul_self_lt_mul_self (show x < 2*t by omega)
    obtain h | h := hs.twoDigits hlt
    · exact False.elim (square_add_one hxpos h.symm)
    · have hxy : x < y := Nat.mul_self_lt_mul_self_iff.mp (by omega)
      have hd : x+(y-x) = y := by omega
      exact ⟨y-x,y+x,by omega,by grind,by omega⟩

/-- An exact finite divisor description of the sequence at every even base. -/
theorem minimum_iff_least_candidate {t x : Nat} (ht : 2 ≤ t) :
    Minimum (2*t) (x*x) ↔
    FactorCandidate t x ∧ ∀ z, FactorCandidate t z → x ≤ z := by
  constructor
  · rintro ⟨hgood,hmin⟩
    have hx := Nat.mul_self_le_mul_self_iff.mp (hmin _ (even_upper_witness t ht))
    refine ⟨(candidate_iff ht hx).2 hgood,?_⟩
    intro z hz
    exact Nat.mul_self_le_mul_self_iff.mp (hmin _ ((candidate_iff ht hz.1).1 hz))
  · rintro ⟨hx,hmin⟩
    refine ⟨(candidate_iff ht hx.1).1 hx,?_⟩
    rintro s ⟨z,y,rfl,hs⟩
    apply Nat.mul_self_le_mul_self
    by_cases hz : z ≤ t
    · exact hmin _ ((candidate_iff ht hz).2 ⟨z,y,rfl,hs⟩)
    · have := hx.1
      omega


private theorem odd_class_square_mod (x : Nat) : x*x % 4 = x%2 := by
  rw [Nat.mul_mod]
  have h : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> omega

private theorem odd_class_units {t b : Nat} (ht : 5 ≤ t) (hb : b = 4*t+3) :
    (t*t)%b+1 < b := by
  by_cases hs : t = 5
  · subst t; subst b; decide
  have hpos : 0 < b := by omega
  have hr := Nat.mod_lt (t*t) hpos
  by_contra! hbad
  have hrep := Nat.div_add_mod (t*t) b
  have hprod : b*((t*t)/b+1) = t*t+1 := by grind
  have hsmall : 3 ≤ 4*t := by omega
  have hadd : 4*t-3+3 = 4*t := by omega
  have hsum : b*(4*t-3)+25 = 16*(t*t+1) := by grind
  have hdiv : b ∣ b*(4*t-3)+25 := ⟨16*((t*t)/b+1), by grind⟩
  have h25 : b ∣ 25 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right b (4*t-3))).2 hdiv
  have := Nat.le_of_dvd (by decide : 0 < 25) h25
  omega

/-- For an odd base, a square with exactly two digits can remain square
after incrementing both digits exactly at the stated bases. -/
theorem odd_two_digit_iff (b : Nat) (hodd : b%2 = 1) :
    (∃ s : Nat, b ≤ s ∧ s < b*b ∧ Admissible b s) ↔ b%4 = 3 ∧ 23 ≤ b := by
  constructor
  · rintro ⟨_,hlow,hlen,x,y,rfl,shift⟩
    have xpos : 0 < x := by have := shift.positive; grind
    obtain tiny | h := shift.twoDigits hlen
    · exact False.elim (square_add_one xpos tiny.symm)
    have sx := odd_class_square_mod x
    have sy := odd_class_square_mod y
    have hm : b%4 = 3 := by omega
    have hxy : x < y := Nat.mul_self_lt_mul_self_iff.mp (by omega)
    have hgap : x+2 ≤ y := by omega
    have hs := Nat.mul_self_le_mul_self hgap
    have hbound : 4*x+3 ≤ b := by grind
    refine ⟨hm, ?_⟩
    by_contra! hsmall
    have hx : x ≤ 4 := by omega
    have hx2 := Nat.mul_le_mul_left x hx
    omega
  · rintro ⟨hm,hb⟩
    let t := b/4
    have ht : 5 ≤ t := by dsimp [t]; omega
    have he : b = 4*t+3 := by dsimp [t]; omega
    have hs : b ≤ t*t := by
      have := Nat.mul_le_mul_right t ht
      grind
    have hlt : t < b := by omega
    have hlen := Nat.mul_self_lt_mul_self hlt
    refine ⟨t*t,hs,hlen,t,t+2,rfl,?_⟩
    let q := (t*t)/b
    let r := (t*t)%b
    have hq : 0 < q := Nat.div_pos hs (by omega)
    have hq_lt : q < t := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2
      exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have hr := odd_class_units ht he
    have hshift := (Shift.single hq (show q+1 < b by omega)).append (d := r) hr
    have hx : b*q+r = t*t := Nat.div_add_mod _ _
    have hy : b*(q+1)+(r+1) = (t+2)*(t+2) := by grind
    exact hx ▸ hy ▸ hshift


/-- Complete classification of bases at least three with a two-digit
positive square that remains square when both digits are increased. -/
theorem two_digit_bases (b : Nat) (hb : 3 ≤ b) :
    (∃ s : Nat, b ≤ s ∧ s < b*b ∧ Admissible b s) ↔
    b%2 = 0 ∨ (b%4 = 3 ∧ 23 ≤ b) := by
  by_cases he : b%2 = 0
  · have ht : 2 ≤ b/2 := by omega
    have hr : 2*(b/2) = b := by omega
    have hs := even_upper_witness (b/2) ht
    rw [hr] at hs
    exact ⟨fun _ => Or.inl he, fun _ =>
      ⟨_,lower_bound hs,Nat.mul_self_lt_mul_self (by omega),hs⟩⟩
  · simpa [he] using odd_two_digit_iff b (by omega)

end ExtremalBases
