import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
A divisor sieve for the ternary square-shift question in OEIS A402459.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
-/

namespace TernarySuffix

/-- The lowest k ternary digits of n avoid the digit 2. -/
def legal : Nat → Nat → Bool
  | 0, _ => true
  | k+1, n => (n%3 != 2) && legal k (n/3)

theorem legal_add (k n z : Nat) : legal k (n + 3^k*z) = legal k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show 3^(k+1)*z = 3*(3^k*z) by rw [Nat.pow_succ]; grind]
    simp only [legal, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    rw [ih]

theorem legal_next (k n : Nat) :
    legal (k+1) n = (legal k n && (n/(3^k)%3 != 2)) := by
  induction k generalizing n with
  | zero => simp [legal]
  | succ k ih =>
    change ((n%3 != 2) && legal (k+1) (n/3)) = (((n%3 != 2) && legal k (n/3)) && (n/(3^(k+1))%3 != 2))
    rw [ih]
    simp only [Bool.and_assoc, Nat.div_div_eq_div_mul,
      show 3^(k+1) = 3*3^k by rw [Nat.pow_succ]; omega]

/-- Indicator for a legal suffix of a unit square. -/
def unitWeight (k x : Nat) : Nat :=
  if x%3 ≠ 0 ∧ legal k (x*x) = true then 1 else 0

/-- The indicator for a legal suffix of a square with root divisible by 3. -/
def rootWeight (k x : Nat) : Nat :=
  if x%3 = 0 ∧ legal k (x*x) = true then 1 else 0

def unitCount (k : Nat) : Nat := ∑ x ∈ Finset.range (3^k), unitWeight k x

def rootCount (k : Nat) : Nat := ∑ x ∈ Finset.range (3^k), rootWeight k x

private theorem sum_high (m : Nat) (f : Nat → Nat) :
    ∑ x ∈ Finset.range (3*m), f x =
    ∑ x ∈ Finset.range m, (f x + f (x+m) + f (x+2*m)) := by
  rw [show 3*m = (m+m)+m by omega, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intros
    congr 1; omega
  · apply Finset.sum_congr rfl
    intros
    congr 1; omega

private theorem sum_low (m : Nat) (f : Nat → Nat) :
    ∑ x ∈ Finset.range (3*m), f x =
    ∑ x ∈ Finset.range m, (f (3*x) + f (3*x+1) + f (3*x+2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3*(m+1) = 3*m+1+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

private theorem digit_lift (k x c : Nat) (hk : 0 < k) :
    legal (k+1) ((x + c*3^k)*(x+c*3^k)) =
      (legal k (x*x) && ((x*x/3^k+2*c*x)%3 != 2)) := by
  let m := 3^k
  have hm : 0<m := Nat.pow_pos (by decide)
  have h3 : m%3=0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp [m,Nat.pow_succ]
  change legal (k+1) ((x+c*m)*(x+c*m)) = _
  rw [legal_next, show (x+c*m)*(x+c*m) = x*x+m*(2*c*x+c*c*m) by grind,
    show legal k (x*x+m*(2*c*x+c*c*m)) = legal k (x*x) from legal_add _ _ _]
  change (legal k (x*x) && (((x*x+m*(2*c*x+c*c*m))/m)%3 != 2)) = _
  rw [Nat.add_mul_div_left _ _ hm]
  have ez : (x*x/m+(2*c*x+c*c*m))%3 = (x*x/m+2*c*x)%3 := by
    simp [Nat.add_mod,Nat.mul_mod,h3]
  rw [ez]

private theorem unit_lifts (k x : Nat) (hk : 0 < k) :
    unitWeight (k+1) x + unitWeight (k+1) (x+3^k) +
      unitWeight (k+1) (x+2*(3^k)) = 2 * unitWeight k x := by
  have h3 : 3^k%3=0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp [Nat.pow_succ]
  have h0 := digit_lift k x 0 hk
  have h1 := digit_lift k x 1 hk
  have h2 := digit_lift k x 2 hk
  simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.one_mul,Nat.mul_one] at h0 h1
  have e1 : (x+3^k)%3=x%3 := by simp [Nat.add_mod,h3]
  have e2 : (x+2*3^k)%3=x%3 := by simp [Nat.add_mod,Nat.mul_mod,h3]
  simp only [unitWeight,e1,e2,h0,h1,h2,Bool.and_eq_true,bne_iff_ne,Nat.reduceMul]
  generalize x*x/3^k = w
  have ew2 : (w+2*x)%3 = (w%3+2*(x%3))%3 := by simp [Nat.add_mod,Nat.mul_mod]
  have ew4 : (w+4*x)%3 = (w%3+4*(x%3))%3 := by simp [Nat.add_mod,Nat.mul_mod]
  rw [ew2,ew4]
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hw : w%3=0 ∨ w%3=1 ∨ w%3=2 := by omega
  rcases hx with hx | hx | hx <;> rcases hw with hw | hw | hw <;>
    cases h : legal k (x*x) <;> simp [hx,hw]

theorem unit_succ {k : Nat} (hk : 0 < k) : unitCount (k+1) = 2*unitCount k := by
  unfold unitCount
  rw [show 3^(k+1) = 3*(3^k) by rw [Nat.pow_succ]; omega, sum_high, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => unit_lifts k x hk)

/-- Periodicity of the k-digit suffix as a function of the square root. -/
theorem square_add_period (k x z : Nat) :
    legal k ((x+z*3^k)*(x+z*3^k)) = legal k (x*x) := by
  rw [show (x+z*3^k)*(x+z*3^k) = x*x+3^k*(2*x*z+z*z*3^k) by grind]
  exact legal_add _ _ _

private def totalWeight (k x : Nat) : Nat := if legal k (x*x) = true then 1 else 0

private theorem weight_split (k x : Nat) : totalWeight k x = unitWeight k x + rootWeight k x := by
  by_cases h : x%3=0 <;> cases h' : legal k (x*x) <;> simp [totalWeight,unitWeight,rootWeight,h,h']

private theorem root_triple (k x : Nat) :
    rootWeight (k+2) (3*x) + rootWeight (k+2) (3*x+1) + rootWeight (k+2) (3*x+2) =
    totalWeight k x := by
  have sq : (3*x)*(3*x) = 3*(3*(x*x)) := by grind
  simp [rootWeight,totalWeight,sq,legal,Nat.add_mod,Nat.mul_mod]

theorem root_step (k : Nat) : rootCount (k+2) = 3 * (unitCount k + rootCount k) := by
  unfold rootCount
  rw [show 3^(k+2) = 3*3^(k+1) by rw [Nat.pow_succ]; omega, sum_low]
  simp only [root_triple]
  rw [show 3^(k+1) = 3*3^k by rw [Nat.pow_succ]; omega, sum_high]
  unfold unitCount
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have e1 := square_add_period k x 1
  simp only [Nat.one_mul] at e1
  have e2 := square_add_period k x 2
  rw [← weight_split]
  cases h : legal k (x*x) <;> simp [totalWeight,e1,e2,h]

theorem unit_count (k : Nat) (hk : 0 < k) : unitCount k = 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k; decide
    · rw [unit_succ (by omega), ih (by omega), Nat.pow_succ]
      omega

/-- The number of admissible square roots divisible by three at an even
suffix length 2(j+1). An additive identity avoids truncated subtraction. -/
theorem root_even (j : Nat) : rootCount (2*(j+1)) + 3*3^(j+1) = 3*4^(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1+1)=2*(j+1)+2 by omega, root_step, unit_count _ (by omega)]
    rw [show (2:Nat)^(2*(j+1))=4^(j+1) by rw [Nat.pow_mul]]
    rw [Nat.pow_succ 3 (j+1), Nat.pow_succ 4 (j+1)]
    omega

/-- The corresponding exact count for an odd suffix length. -/
theorem root_odd (j : Nat) : rootCount (2*j+1) + 5*3^j = 6*4^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, root_step, unit_count _ (by omega)]
    rw [Nat.pow_succ 2 (2*j), show (2:Nat)^(2*j)=4^j by rw [Nat.pow_mul]]
    rw [Nat.pow_succ 3 j, Nat.pow_succ 4 j]
    omega


/-- The actual set of residue representatives counted by rootCount. -/
def goodRoots (k : Nat) : Finset Nat :=
  (Finset.range (3^k)).filter fun x => x%3 = 0 ∧ legal k (x*x) = true

theorem card_goodRoots (k : Nat) : (goodRoots k).card = rootCount k := by
  simp [rootCount,rootWeight,goodRoots]

private theorem legal_zero (k : Nat) : legal k 0 = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [legal, ih]

theorem legal_of_digits (k x : Nat) (hx : 2 ∉ Nat.digits 3 x) : legal k x = true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases h : x=0
    · subst x; exact legal_zero _
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h] at hx
      simp only [List.mem_cons,not_or] at hx
      simp [legal,show x%3 ≠ 2 from Ne.symm hx.1,ih _ hx.2]

theorem square_reduce (k x : Nat) :
    legal k ((x%(3^k))*(x%(3^k))) = legal k (x*x) := by
  have he := square_add_period k (x%(3^k)) (x/(3^k))
  rw [Nat.mul_comm (x/3^k), Nat.mod_add_div] at he
  exact he.symm

/-- The ternary repunit with L digits. -/
def rep : Nat → Nat
  | 0 => 0
  | L+1 => rep L+3^L

theorem twice_rep (L : Nat) : 2*rep L+1 = 3^L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [rep,Nat.pow_succ]; omega

theorem rep_formula (L : Nat) : rep L = (3^L-1)/2 := by
  have := twice_rep L
  omega

theorem rep_add (k j : Nat) : rep (k+j) = rep k+3^k*rep j := by
  induction j with
  | zero => simp [rep]
  | succ j ih =>
    rw [show k+(j+1)=k+j+1 by omega,rep,ih,rep,Nat.pow_add]
    grind

theorem rep_reduce {k L : Nat} (hk : k ≤ L) : rep L % (3^k) = rep k := by
  have := twice_rep k
  rw [← Nat.add_sub_of_le hk, rep_add, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem rep_unit {k : Nat} (hk : 0 < k) : rep k % 3=1 := by
  have h := rep_reduce (k:=1) (L:=k) hk
  exact h

theorem root_multiple_three {d x R : Nat} (hr : R % 3 = 1) (h : d*(d+2*x)=R) :
    x%3=0 := by
  have he : (d%3)*((d%3)+2*(x%3))%3=1 := by
    simpa [← h,Nat.mul_mod,Nat.add_mod] using hr
  have hd : d%3=0 ∨ d%3=1 ∨ d%3=2 := by omega
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases hd with hd | hd | hd <;> rcases hx with hx | hx | hx <;> simp_all

theorem good_root_of_candidate {L k d e x : Nat} (hk : 0 < k) (hL : k ≤ L)
    (hf : d*e = (3^L-1)/2) (he : e=d+2*x) (hx : 2 ∉ Nat.digits 3 (x*x)) :
    x%(3^k) ∈ goodRoots k := by
  have hr := rep_unit (k:=L) (by omega)
  have hm := root_multiple_three hr (show d*(d+2*x)=rep L by rw [← he,hf,rep_formula])
  have hdvd : 3 ∣ 3^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  simp [goodRoots,Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)),
    Nat.mod_mod_of_dvd _ hdvd, hm, square_reduce, legal_of_digits k _ hx]

end TernarySuffix

namespace TernaryLift

private theorem coprime_three_pow (k b : ℕ) (hb : b % 3 ≠ 0) :
    (3^k).Coprime b := by
  apply Nat.Coprime.pow_left
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  exact fun h => hb (Nat.mod_eq_zero_of_dvd h)

private def poly (L B a : ℕ) := a*(3*a+L)+B

private theorem poly_injective (L B k : ℕ) (hL : L % 3 ≠ 0) {a b : ℕ}
    (h : poly L B a ≡ poly L B b [MOD 3^k]) : a ≡ b [MOD 3^k] := by
  let C := 3*(a+b)+L
  have hC : C%3 ≠ 0 := by dsimp [C]; omega
  apply Nat.ModEq.cancel_right_of_coprime (coprime_three_pow k C hC)
  have h₁ := (Nat.ModEq.add_right_cancel' B h).add_right (3*a*b)
  calc
    a*C = a*(3*a+L)+3*a*b := by dsimp [C]; ring
    _ ≡ b*(3*b+L)+3*a*b [MOD 3^k] := h₁
    _ = b*C := by dsimp [C]; ring

private theorem poly_bijective (L B k : ℕ) (hL : L % 3 ≠ 0) (target : ℕ) :
    ∃! t : Fin (3^k), poly L B t ≡ target [MOD 3^k] := by
  let f (t : Fin (3^k)) : Fin (3^k) :=
    ⟨poly L B t % (3^k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hm : poly L B a ≡ poly L B b [MOD 3^k] := congrArg Fin.val hab
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using
      poly_injective L B k hL hm
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hinj
    (⟨target % 3^k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3^k))
  refine ⟨u, congrArg Fin.val hu, ?_⟩
  intro t ht
  apply hinj
  exact Fin.ext (ht.trans (congrArg Fin.val hu).symm)

private theorem expand_class (c x : ℕ) (hc : c = 1 ∨ c = 2) (hx : x%3=0) (t : ℕ) :
    (3*t+c)*(3*t+c+2*x) = 3*poly (2*c+2*x) (c*(c+2*x)/3) t+1 := by
  have hB : c*(c+2*x) = 3*(c*(c+2*x)/3)+1 := by
    rcases hc with rfl | rfl <;> omega
  simp only [poly]
  calc
    _ = 3*(t*(3*t+(2*c+2*x)))+c*(c+2*x) := by ring
    _ = _ := by omega

private theorem scaled (k a b : ℕ) :
    3*a+1 ≡ 3*b+1 [MOD 3^(k+1)] ↔ a ≡ b [MOD 3^k] := by
  rw [Nat.pow_succ, Nat.mul_comm (3^k) 3]
  constructor
  · intro h
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (h.add_right_cancel' 1)
  · intro h
    exact (h.mul_left' 3).add_right 1

/-- For each admissible class c and each x divisible by three, a unique
    representative of c modulo three is a solution modulo 3^(k+1). -/
theorem unique_in_class (k R x c : ℕ) (hR : R%3=1) (hx : x%3=0) (hc : c=1 ∨ c=2) :
    ∃! d : Fin (3^(k+1)), (d:ℕ)%3=c ∧ (d:ℕ)*(d+2*x) ≡ R [MOD 3^(k+1)] := by
  have hL : (2*c+2*x)%3 ≠ 0 := by rcases hc with rfl | rfl <;> omega
  obtain ⟨u,hu,hunique⟩ := poly_bijective (2*c+2*x) (c*(c+2*x)/3) k hL (R/3)
  have hc3 : c<3 := by omega
  have hp : 3^(k+1) = 3*(3^k) := by ring
  have hdlt : 3*(u:ℕ)+c < 3^(k+1) := by have := u.isLt; omega
  let d₀ : Fin (3^(k+1)) := ⟨3*(u:ℕ)+c,hdlt⟩
  have hR' : R = 3*(R/3)+1 := by omega
  refine ⟨d₀, ⟨by dsimp [d₀]; omega, ?_⟩, ?_⟩
  · change (3*(u:ℕ)+c)*(3*(u:ℕ)+c+2*x) ≡ R [MOD 3^(k+1)]
    rw [expand_class c x hc hx]
    exact hR'.symm ▸ (scaled k _ _).mpr hu
  · rintro d ⟨hclass, hsol⟩
    have hd : (d:ℕ) = 3*((d:ℕ)/3)+c := by omega
    let v : Fin (3^k) := ⟨d.val/3, by have := d.isLt; omega⟩
    have hval : (d:ℕ)*(d+2*x) = 3*poly (2*c+2*x) (c*(c+2*x)/3) v + 1 := by
      calc
        _ = (3*(v:ℕ)+c)*(3*(v:ℕ)+c+2*x) := by rw [← show 3*(v:ℕ)+c = (d:ℕ) from hd.symm]
        _ = _ := expand_class c x hc hx _
    have hm := hsol
    rw [hval] at hm
    have hv : v = u := hunique v ((scaled k _ _).mp (hR' ▸ hm))
    exact Fin.ext (hd.trans (congrArg (fun z : Fin (3^k) => 3*(z:ℕ)+c) hv))

/-- Modulo three, every solution has a unit factor and a root divisible by three. -/
theorem solution_classes {k R d x : ℕ} (hR : R%3 = 1)
    (hs : d*(d+2*x) ≡ R [MOD 3^(k+1)]) :
    (d%3=1 ∨ d%3=2) ∧ x%3=0 := by
  have h₃ : d*(d+2*x) ≡ R [MOD 3] :=
    hs.of_dvd ⟨3^k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  change d*(d+2*x)%3=R%3 at h₃
  rw [hR,Nat.mul_mod,Nat.add_mod,Nat.mul_mod 2 x] at h₃
  have hd : d%3=0 ∨ d%3=1 ∨ d%3=2 := by omega
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases hd with hd|hd|hd <;> rcases hx with hx|hx|hx <;> simp_all

private theorem cancel_root (k d a b : ℕ) (hd : d%3≠0)
    (hs : d*(d+2*a) ≡ d*(d+2*b) [MOD 3^k]) : a ≡ b [MOD 3^k] := by
  have hcop := coprime_three_pow k (2*d) (by omega)
  apply Nat.ModEq.cancel_left_of_coprime hcop
  apply Nat.ModEq.add_left_cancel' (d*d)
  convert hs using 1 <;> ring

/-- Each unit factor corresponds to exactly one central root modulo the modulus. -/
theorem unique_root (k R d : ℕ) (hR : R%3=1) (hd : d%3≠0) :
    ∃! x : Fin (3^(k+1)), (x:ℕ)%3=0 ∧ d*(d+2*(x:ℕ)) ≡ R [MOD 3^(k+1)] := by
  let n := 3^(k+1)
  have hn : 0<n := Nat.pow_pos (by decide)
  let f (x : Fin n) : Fin n := ⟨d*(d+2*(x:ℕ)) % n, Nat.mod_lt _ hn⟩
  have hinj : Function.Injective f := by
    intro a b h
    have hm := cancel_root (k+1) d a b hd (congrArg Fin.val h)
    apply Fin.ext
    simpa only [Nat.ModEq, ← show n = 3^(k+1) from rfl,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hm
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hinj (⟨R%n,Nat.mod_lt _ hn⟩ : Fin n)
  have hm : d*(d+2*(w:ℕ)) ≡ R [MOD 3^(k+1)] := congrArg Fin.val hw
  refine ⟨w,⟨(solution_classes hR hm).2, hm⟩, ?_⟩
  rintro x ⟨_,hx⟩
  apply hinj
  exact Fin.ext (hx.trans hm.symm)

def factorFiber (k R x : ℕ) : Finset ℕ :=
  (Finset.range (3^(k+1))).filter (fun d => d*(d+2*x) ≡ R [MOD 3^(k+1)])

@[simp] theorem mem_factorFiber {k R x d : ℕ} :
    d ∈ factorFiber k R x ↔ d < 3^(k+1) ∧ d*(d+2*x) ≡ R [MOD 3^(k+1)] := by
  simp [factorFiber]

theorem card_factorFiber (k R x : ℕ) (hR : R%3=1) (hx : x%3=0) :
    (factorFiber k R x).card = 2 := by
  obtain ⟨a,⟨ha,has⟩,hau⟩ := unique_in_class k R x 1 hR hx (Or.inl rfl)
  obtain ⟨b,⟨hb,hbs⟩,hbu⟩ := unique_in_class k R x 2 hR hx (Or.inr rfl)
  have hab : (a:ℕ)≠(b:ℕ) := by omega
  have hf : factorFiber k R x = {(a:ℕ),(b:ℕ)} := by
    ext d
    simp only [mem_factorFiber,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hbound, hs⟩
      let v : Fin (3^(k+1)) := ⟨d,hbound⟩
      rcases (solution_classes hR hs).1 with hd|hd
      · exact Or.inl (congrArg Fin.val (hau v ⟨hd,hs⟩))
      · exact Or.inr (congrArg Fin.val (hbu v ⟨hd,hs⟩))
    · rintro (rfl|rfl)
      · exact ⟨a.isLt,has⟩
      · exact ⟨b.isLt,hbs⟩
  rw [hf, Finset.card_insert_of_notMem (by simpa using hab), Finset.card_singleton]

/-- The residues of all factors associated to one of the specified root residues. -/
def factorResidues (k R : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.biUnion (factorFiber k R)

@[simp] theorem mem_factorResidues {k R d : ℕ} {s : Finset ℕ} :
    d ∈ factorResidues k R s ↔ ∃ x ∈ s, d < 3^(k+1) ∧ d*(d+2*x) ≡ R [MOD 3^(k+1)] := by
  simp [factorResidues]

theorem card_factorResidues (k R : ℕ) (s : Finset ℕ) (hR : R%3=1)
    (hs : ∀ x ∈ s, x < 3^(k+1) ∧ x%3=0) :
    (factorResidues k R s).card = 2*s.card := by
  unfold factorResidues
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _x ∈ s, 2 := by
        apply Finset.sum_congr rfl
        exact fun x hx => card_factorFiber k R x hR (hs x hx).2
      _ = _ := by simp [Nat.mul_comm]
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro d hda hdb
    have hm := (mem_factorFiber.mp hda).2
    have hd := (solution_classes hR hm).1
    have hx := cancel_root (k+1) d a b (by omega) (hm.trans (mem_factorFiber.mp hdb).2.symm)
    apply hab
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hs a ha).1,Nat.mod_eq_of_lt (hs b hb).1] using hx

end TernaryLift
namespace TernarySuffix

/-- Surviving factor classes at positive depth k. -/
def sieve (k : Nat) : Finset Nat :=
  TernaryLift.factorResidues (k-1) (rep k) (goodRoots k)

theorem card_sieve (k : Nat) (hk : 0 < k) : (sieve k).card = 2*rootCount k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  unfold sieve
  rw [TernaryLift.card_factorResidues, card_goodRoots]
  · exact rep_unit (by omega)
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hx
    exact ⟨Finset.mem_range.mp h1,h2⟩

/-- Every exact factor pair from the ternary square question survives at all
suffix depths up to its digit length. The residue set depends only on k. -/
theorem divisor_obstruction {L k d e x : Nat} (hk : 0 < k) (hL : k ≤ L)
    (hf : d*e = (3^L-1)/2) (he : e=d+2*x) (hx : 2 ∉ Nat.digits 3 (x*x)) :
    d % (3^k) ∈ sieve k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  unfold sieve
  simp only [TernaryLift.mem_factorResidues]
  let m := 3^(i+1)
  refine ⟨x%m, good_root_of_candidate hk hL hf he hx, Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
  have hd := Nat.mod_modEq d m
  have hxx := Nat.mod_modEq x m
  have hmod : rep L ≡ rep (i+1) [MOD m] := by
    change rep L % (3^(i+1)) = rep (i+1) % (3^(i+1))
    rw [rep_reduce hL, rep_reduce (le_refl _)]
  calc
    (d%m) * (d%m+2*(x%m)) ≡ d*(d+2*x) [MOD m] := hd.mul (hd.add (hxx.mul_left 2))
    _ = rep L := by rw [← he, hf, rep_formula]
    _ ≡ rep (i+1) [MOD m] := hmod

/-- Increasing every ternary digit adds the repunit of the same length. -/
theorem shift_value (ds : List Nat) :
    Nat.ofDigits 3 (ds.map (fun a => a+1)) = Nat.ofDigits 3 ds + rep ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,Nat.ofDigits_cons,List.length_cons,rep,ih]
    have := twice_rep ds.length
    grind

/-- In the original sequence formulation the difference of the two square
roots belongs to the sieve. -/
theorem shifted_square_obstruction {k x y : Nat} (hk : 0 < k)
    (hL : k ≤ (Nat.digits 3 (x*x)).length) (hx : 2 ∉ Nat.digits 3 (x*x))
    (hy : Nat.ofDigits 3 ((Nat.digits 3 (x*x)).map (fun a => a+1)) = y*y) :
    (y-x) % (3^k) ∈ sieve k := by
  let L := (Nat.digits 3 (x*x)).length
  have hshift := shift_value (Nat.digits 3 (x*x))
  rw [hy,Nat.ofDigits_digits] at hshift
  change y*y = x*x + rep L at hshift
  have hxy : x ≤ y := Nat.mul_self_le_mul_self_iff.mp (by omega)
  have hdiff : x+(y-x) = y := by omega
  have hprod : (y-x)*(y+x)=rep L := by grind
  exact divisor_obstruction hk hL (hprod.trans (rep_formula L)) (by omega) hx

theorem sieve_even (j : Nat) :
    (sieve (2*(j+1))).card + 6*3^(j+1) = 6*4^(j+1) := by
  rw [card_sieve _ (by omega)]
  have := root_even j
  omega

theorem sieve_odd (j : Nat) : (sieve (2*j+1)).card + 10*3^j = 12*4^j := by
  rw [card_sieve _ (by omega)]
  have := root_odd j
  omega

/-- The proportion among all 2 * 3^(k-1) unit residues is bounded by
9*(2/3)^k. -/
theorem sieve_bound (k : Nat) (hk : 0 < k) : (sieve k).card ≤ 6*2^k := by
  by_cases h : k%2=0
  · let j := k/2-1
    have he : k = 2*(j+1) := by dsimp [j]; omega
    rw [he, Nat.pow_mul]
    have := sieve_even j
    change (sieve (2*(j+1))).card ≤ 6*4^(j+1)
    omega
  · let j := k/2
    have he : k = 2*j+1 := by dsimp [j]; omega
    rw [he, Nat.pow_succ, Nat.pow_mul]
    have := sieve_odd j
    change (sieve (2*j+1)).card ≤ 6*(4^j*2)
    omega

theorem sieve_at_32 : (sieve 32).card = 25511523450 := by
  have h := sieve_even 15
  rw [show (2:Nat)*(15+1)=32 by decide, show (6:Nat)*3^(15+1)=258280326 by decide,
    show (6:Nat)*4^(15+1)=25769803776 by decide] at h
  exact Nat.add_right_cancel (m := 258280326) (h.trans (by decide))

end TernarySuffix
