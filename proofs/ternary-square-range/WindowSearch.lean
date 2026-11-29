import WindowCore
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Ring

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace TernaryRange

private theorem forbidden_zero (k : Nat) : forbidden k 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [forbidden,ih]

theorem forbidden_false_of_digits {n : Nat} (hn : 2 ∉ Nat.digits 3 n) (k : Nat) :
    forbidden k n = false := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hz : n=0
    · subst n; exact forbidden_zero _
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hz] at hn
      simp only [List.mem_cons,not_or] at hn
      simp [forbidden,show n%3 ≠ 2 from Ne.symm hn.1,ih hn.2]

private theorem positive_product {fs : List Nat} (hs : ∀ p ∈ fs,p.Prime) : 0<fs.prod := by
  induction fs with
  | nil => decide
  | cons p fs ih =>
    exact Nat.mul_pos (hs _ (by simp)).pos (ih (fun q h => hs q (by simp [h])))

theorem covers_divisor {L R lo hi a rem t : Nat} {fs : List Nat}
    (asserted : verifyWindow L R lo hi fs a rem = true)
    (factors : ∀ p ∈ fs, p.Prime) (prod : rem = fs.prod)
    (dv : t ∣ rem) (positive : 0 < t) (low : lo ≤ a*t) (high : a*t ≤ hi) :
    crossing L R lo hi (a*t) = true := by
  induction fs generalizing a rem t with
  | nil =>
    have ht := Nat.eq_one_of_dvd_one (show t ∣ 1 by simpa [prod] using dv)
    simpa [ht,verifyWindow] using asserted
  | cons p ps ih =>
    have hp := factors p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q h => factors q (by simp [h])
    have hrem : rem = p*ps.prod := prod
    have hrempos : 0 < rem := hrem ▸ Nat.mul_pos hp.pos (positive_product hps)
    have hsup := Nat.mul_le_mul_left a (Nat.le_of_dvd hrempos dv)
    have hlow' := Nat.le_mul_of_pos_right a positive
    have hskip : ¬ (hi < a ∨ a*rem < lo) := by omega
    simp only [verifyWindow,if_neg hskip,Bool.and_eq_true] at asserted
    have hquot : rem/p=ps.prod := by rw [hrem,Nat.mul_div_cancel_left _ hp.pos]
    by_cases hpt : p ∣ t
    · obtain ⟨u,hu⟩ := hpt
      have hdu : u ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos (show p*u ∣ p*ps.prod by rwa [←hu,←hrem])
      have he : (a*p)*u=a*t := by rw [hu,Nat.mul_assoc]
      have hh := ih asserted.2 hps hquot (hquot ▸ hdu) (Nat.pos_of_ne_zero (fun hz => by rw [hz,Nat.mul_zero] at hu; omega))
          (he ▸ low) (he ▸ high)
      simpa [he] using hh
    · have hdu : t ∣ ps.prod := (hp.coprime_iff_not_dvd.mpr hpt).symm.dvd_of_dvd_mul_left (hrem ▸ dv)
      exact ih asserted.1 hps hquot (hquot ▸ hdu) positive low high

theorem no_root_in_window {L R lo hi d e x : Nat} {fs : List Nat}
    (hR : fs.prod=R) (primes : ∀ p ∈ fs, p.Prime)
    (checked : verifyWindow L R lo hi fs 1 R=true)
    (hd : 0<d) (hprod : d*e=R) (he : e=d+2*x)
    (inl : lo≤d) (inh : d≤hi) : 2 ∈ Nat.digits 3 (x*x) := by
  have hdv : d ∣ R := ⟨e,hprod.symm⟩
  have hs := covers_divisor checked primes hR.symm hdv hd (by simpa using inl) (by simpa using inh)
  have hdiv : R/d=e := by rw [←hprod,Nat.mul_div_cancel_left _ hd]
  have heven : (e-d)%2 ≠ 1 := by omega
  have hroot : (e-d)/2=x := by omega
  simp only [Nat.one_mul,crossing,if_pos (And.intro inl inh),hdiv,if_neg heven,hroot] at hs
  by_contra! h
  have hf := forbidden_false_of_digits h L
  simp_all

/-- Both the shift and the maximal clean digit expansion are obtained by
appending one ternary digit. -/
private theorem digit_estimates (ds : List ℕ) (hd : ∀ a ∈ ds,a≤1) :
    2*Nat.ofDigits 3 (ds.map (fun a => a+1)) + 1 =
        2*Nat.ofDigits 3 ds + 3^ds.length ∧
    2*Nat.ofDigits 3 ds + 1 ≤ 3^ds.length := by
  induction ds with
  | nil => decide
  | cons a ds ih =>
    have ha := hd a (by simp)
    obtain ⟨hs,hm⟩ := ih (fun j hj => hd j (by simp [hj]))
    simp only [List.map_cons,Nat.ofDigits_cons,List.length_cons,Nat.pow_succ]
    constructor <;> omega

/-- A cut on the factor ratio gives the required closed integer search window. -/
private theorem factor_window {x d e R lo hi : ℕ} (hd : 0<d) (de : d*e=R)
    (he : e=d+2*x) (height : 2*R+1 ≤ 3*(x*x)) (maximal : x*x≤R)
    (hlow : 6*(lo-1)^2 ≤ R) (hhigh : R ≤ 4*(hi+1)^2) :
    lo≤d ∧ d≤hi := by
  have above : 4*d < e := by
    by_contra! small
    have hb := Nat.mul_le_mul (show 2*x ≤ 3*d by omega) (show 8*x ≤ 3*e by omega)
    nlinarith only [hb,height,de]
  have below : e < 6*d := by
    by_contra! large
    have hb := Nat.mul_le_mul (show 5*d ≤ 2*x by omega) (show 5*e ≤ 12*x by omega)
    have hp : 0<R := de ▸ Nat.mul_pos hd (by omega)
    nlinarith only [hb,maximal,de,hp]
  constructor
  · by_contra! hl
    have hmono := Nat.mul_self_le_mul_self (show d ≤ lo-1 by omega)
    have hprod := Nat.mul_lt_mul_of_pos_left below hd
    nlinarith only [hlow,de,hprod,hmono]
  · by_contra! hh
    have hmono := Nat.mul_self_le_mul_self (show hi+1 ≤ d by omega)
    have hprod := Nat.mul_lt_mul_of_pos_left above hd
    nlinarith only [hhigh,de,hprod,hmono]

/-- A checked row rules out every pair of squares in the exact ternary
digit-shift problem at that length. -/
theorem noSolutionOfRow {L R lo hi limit : ℕ} {fs : List ℕ} (hL : 0<L)
    (hR : R=(3^L-1)/2) (hlow : 6*(lo-1)^2 ≤ R) (hhigh : R ≤ 4*(hi+1)^2)
    (hfac : fs.prod=R) (primes : ∀ p ∈ fs, p.Prime)
    (checked : verifyWindow limit R lo hi fs 1 R=true)
    (x y : ℕ) (length : (Nat.digits 3 (x*x)).length=L)
    (clean : 2 ∉ Nat.digits 3 (x*x))
    (shift : Nat.ofDigits 3 ((Nat.digits 3 (x*x)).map (fun a => a+1))=y*y) : False := by
  have hp := digit_estimates (Nat.digits 3 (x*x)) (by
    intro a ha
    have hlt : a<3 := Nat.digits_lt_base (by decide) ha
    have hne : a≠2 := fun he => clean (he ▸ ha)
    omega)
  rw [length,shift,Nat.ofDigits_digits] at hp
  have hpow : 2*R+1 = 3^L := by omega
  have hpos : x*x≠0 := by
    intro hx
    rw [hx,Nat.digits_zero,List.length_nil] at length
    omega
  have hl := Nat.base_pow_length_digits_le 3 (x*x) (by decide) hpos
  rw [length,← hpow] at hl
  have hRpos : 0<R := by
    have hp3 : 3^1 ≤ 3^L := Nat.pow_le_pow_right (by decide) hL
    omega
  have hxy : x<y := Nat.mul_self_lt_mul_self_iff.mp (by omega)
  let d := y-x
  let e := y+x
  have hd : 0<d := by dsimp [d]; omega
  have yd : y=d+x := by dsimp [d]; omega
  have he : e=d+2*x := by dsimp [e]; omega
  have de : d*e=R := by
    obtain ⟨hs,_⟩ := hp
    rw [yd,← hpow] at hs
    rw [he]
    nlinarith only [hs]
  obtain ⟨low,high⟩ := factor_window hd de he hl (by omega) hlow hhigh
  exact clean (no_root_in_window hfac primes checked hd de he low high)

end TernaryRange
