import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Ring

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace TernaryRange

/-- Repeated squaring with a bounded number of binary digits.
All intermediate multiplies are reduced modulo p. -/
def powerLoop (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc%p
  | fuel+1, e, a, acc =>
    if e=0 then acc%p else
    powerLoop p fuel (e/2) ((a*a)%p) (if e%2=0 then acc else a*acc%p)

private theorem loop_cast (p fuel e a acc : Nat) (h : e<2^fuel) :
    (powerLoop p fuel e a acc : ZMod p) = (a : ZMod p)^e * (acc : ZMod p) := by
  induction fuel generalizing e a acc with
  | zero =>
    simp only [Nat.pow_zero] at h
    have he : e=0 := by omega
    simp [powerLoop,he,ZMod.natCast_mod]
  | succ fuel ih =>
    rw [powerLoop]
    split
    · rename_i he
      simp [he,ZMod.natCast_mod]
    · have hs : e/2 < 2^fuel := by rw [Nat.pow_succ] at h; omega
      rw [ih _ _ _ hs]
      by_cases he : e%2=0
      · simp only [he,ite_true,ZMod.natCast_mod,Nat.cast_mul]
        rw [← pow_two, ← pow_mul]
        have := Nat.div_add_mod e 2
        rw [show 2*(e/2)=e by omega]
      · simp only [if_neg he,ZMod.natCast_mod,Nat.cast_mul]
        rw [← pow_two, ← pow_mul]
        rw [← mul_assoc, ← pow_succ, show 2*(e/2)+1=e by omega]

private theorem eq_one_iff (p fuel e a : Nat) (h : e < 2^fuel) :
    (a : ZMod p)^e = 1 ↔
      (powerLoop p fuel e a 1)%p = 1%p := by
  have hc := loop_cast p fuel e a 1 h
  simp only [Nat.cast_one,mul_one] at hc
  calc
    _ ↔ ((powerLoop p fuel e a 1 : Nat) : ZMod p) = ((1:Nat):ZMod p) := by simp only [hc,Nat.cast_one]
    _ ↔ _ := ZMod.natCast_eq_natCast_iff' _ _ _

private theorem occurs_of_prime_dvd {q : Nat} (hq : q.Prime) (fs : List Nat)
    (hp : ∀ p ∈ fs, p.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp [List.prod_nil,hq.not_dvd_one] at hd
  | cons a rest ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have eq := (hp a (by simp)).eq_one_or_self_of_dvd q h1
      have := hq.ne_one
      simp [eq.resolve_left this]
    · exact List.mem_cons_of_mem _ (ih (fun p h => hp p (by simp [h])) h2)

theorem certified_prime (p a fuel : Nat) (fs : List Nat)
    (hb : p < 2^fuel) (hp : fs.prod = p-1)
    (hfs : ∀ q ∈ fs, q.Prime)
    (hfull : (powerLoop p fuel (p-1) a 1)%p = 1%p)
    (hpart : fs.all (fun q => (powerLoop p fuel ((p-1)/q) a 1)%p != 1%p) = true) :
    p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · exact (eq_one_iff _ _ _ _ (by omega)).2 hfull
  · intro q hq hqd
    have hd : q ∣ fs.prod := hp ▸ hqd
    have hm := occurs_of_prime_dvd hq fs hfs hd
    have hne := List.all_eq_true.mp hpart q hm
    have he := Nat.div_le_self (p-1) q
    exact fun h => (bne_iff_ne.mp hne) ((eq_one_iff _ _ _ _ (by omega)).1 h)

end TernaryRange
