import WindowSearch

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace TernaryRange

def repunit (L : ℕ) := (3^L - 1)/2

/-- The widened factor interval tested by the verifier. -/
def Candidate (L d e x : ℕ) : Prop :=
  0 < d ∧ d*e = repunit L ∧ e = d+2*x ∧
  repunit L < 6*(d*d) ∧ 4*(d*d) ≤ repunit L

def RejectsAt (L k : ℕ) : Prop :=
  ∀ d e x, Candidate L d e x → forbidden k (x*x) = true

def ExcludesAt (L : ℕ) : Prop :=
  ∀ x y : ℕ, (Nat.digits 3 (x*x)).length = L → 2 ∉ Nat.digits 3 (x*x) →
    Nat.ofDigits 3 ((Nat.digits 3 (x*x)).map (fun a => a+1)) = y*y → False

/-- A checked row rejects every parity-compatible divisor in the stated
window at the given depth, including factors that do not come from solutions. -/
theorem rejectsOfRow {L k R lo hi : ℕ} {fs : List ℕ}
    (hR : R = repunit L) (hlow : 6*(lo-1)^2 ≤ R) (hhigh : R < 4*(hi+1)^2)
    (hfac : fs.prod = R) (primes : ∀ p ∈ fs, p.Prime)
    (checked : verifyWindow k R lo hi fs 1 R = true) : RejectsAt L k := by
  intro d e x hc
  obtain ⟨hd,hde,he,lower,upper⟩ := hc
  rw [← hR] at hde lower upper
  have hld : lo ≤ d := by
    by_contra! hh
    have hm := Nat.mul_self_le_mul_self (show d ≤ lo-1 by omega)
    nlinarith only [hm,hlow,lower]
  have hdh : d ≤ hi := by
    by_contra! hh
    have hm := Nat.mul_self_le_mul_self (show hi+1 ≤ d by omega)
    nlinarith only [hm,hhigh,upper]
  have hdv : d ∣ R := ⟨e,hde.symm⟩
  have hc := covers_divisor checked primes hfac.symm hdv hd (by simpa using hld) (by simpa using hdh)
  have hquot : R/d=e := by rw [← hde,Nat.mul_div_cancel_left _ hd]
  have even : (e-d)%2 ≠ 1 := by omega
  have half : (e-d)/2=x := by omega
  simpa only [Nat.one_mul,crossing,if_pos (And.intro hld hdh),hquot,if_neg even,half] using hc


/-- Combine the numerical row with the two interpretations used in the paper. -/
theorem certifyRow {L k R lo hi : ℕ} {fs : List ℕ}
    (hL : 0 < L) (hR : R = repunit L) (hlow : 6*(lo-1)^2 ≤ R)
    (hhigh : R < 4*(hi+1)^2) (hfac : fs.prod = R)
    (primes : ∀ p ∈ fs, p.Prime) (checked : verifyWindow k R lo hi fs 1 R = true) :
    ExcludesAt L ∧ RejectsAt L k :=
  ⟨noSolutionOfRow hL hR hlow hhigh.le hfac primes checked,
   rejectsOfRow hR hlow hhigh hfac primes checked⟩

theorem cutoff_sharp_at_144 :
    ∃ d e x, Candidate 144 d e x ∧
      forbidden 29 (x*x) = false ∧ forbidden 30 (x*x) = true := by
  refine ⟨7126978790030177896161950028415528,
    35606166442251090404361609836030980, 14239593826110456254099829903807726, ?_⟩
  unfold Candidate repunit
  decide +kernel

/-- The same 30-place rejection claim already fails at the next even length.
This candidate has its first forbidden digit at place 35. -/
theorem cutoff_fails_at_168 :
    ∃ d e x, Candidate 168 d e x ∧ forbidden 30 (x*x) = false ∧
      forbidden 34 (x*x) = false ∧ forbidden 35 (x*x) = true := by
  refine ⟨3975405334808731496400391937577225979148,
    18028491150522471072325981575686286206060,
    7026542907856869787962794819054530113456, ?_⟩
  unfold Candidate repunit
  decide +kernel

end TernaryRange
