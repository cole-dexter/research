/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import PalNibble

namespace PalindromeHamiltonian.Certificate

private theorem aff_inj {a b i j : ℕ} (ha:a<24) (hb:b<24) (hi:i<24) (hj:j<24) :
    affCode a b i = affCode a b j ↔ i=j := by
  constructor
  · intro eq
    have := congrArg asElem eq
    rw [asElem_aff ha hb hi,asElem_aff ha hb hj] at this
    exact (asElem_inj hi hj).mp (mul_left_cancel (mul_right_cancel this))
  · rintro rfl
    rfl

private theorem singleBit {a b j d t i : ℕ} (ha:a<24) (hb:b<24) (hj:j<6) (ht:t<4) (hi:i<24) :
    (bitValue a b j d t).testBit (affCode a b i) = (d.testBit t && decide (4*j+t=i)) := by
  unfold bitValue
  split
  · rename_i hd
    simp only [Nat.testBit_two_pow,hd,Bool.true_and]
    exact decide_eq_decide.mpr (aff_inj ha hb (by omega) hi)
  · rename_i hd
    simp [Bool.eq_false_iff.mpr hd]

private theorem nibBit {a b j d i : ℕ} (ha:a<24) (hb:b<24) (hj:j<6) (hd:d<16) (hi:i<24) :
    (nibTable a b j d).testBit (affCode a b i) =
      (decide (i/4=j) && d.testBit (i%4)) := by
  rw [nib_eq ha hb hj hd]
  simp only [nibSpec,Nat.testBit_or,singleBit ha hb hj (by decide : 0<4) hi,
    singleBit ha hb hj (by decide : 1<4) hi,singleBit ha hb hj (by decide : 2<4) hi,
    singleBit ha hb hj (by decide : 3<4) hi]
  have fin : ∀ (x : Fin 24) (y : Fin 6) (z : Fin 16),
      ((((z.val.testBit 0 && decide (4*y.val+0=x.val)) ||
        (z.val.testBit 1 && decide (4*y.val+1=x.val))) ||
        (z.val.testBit 2 && decide (4*y.val+2=x.val))) ||
        (z.val.testBit 3 && decide (4*y.val+3=x.val))) =
        (decide (x.val/4=y.val) && z.val.testBit (x.val%4)) := by decide +kernel
  exact fin ⟨i,hi⟩ ⟨j,hj⟩ ⟨d,hd⟩

def clearEnds (m p : Nat) := m &&& (m ^^^ (1 ||| 2^p))

theorem clearBit (m p i : Nat) : (clearEnds m p).testBit i = insideBit m p i := by
  simp only [clearEnds,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,insideBit]
  have one : (1:Nat).testBit i = decide (0=i) := Nat.testBit_two_pow (n:=0) (m:=i)
  rw [one]
  have n0 : (i != 0) = !decide (0=i) := by by_cases h : i=0 <;> simp [h,eq_comm (a:=0) (b:=i)]
  have np : (i != p) = !decide (p=i) := by by_cases h : i=p <;> simp [h,eq_comm (a:=p) (b:=i)]
  rw [n0,np]
  cases m.testBit i <;> cases decide (0=i) <;> cases decide (p=i) <;> rfl

def digit (m j : Nat) := (m >>> (4*j))%16

private theorem digitBit (m j i : Nat) (h:i<4) : (digit m j).testBit i = m.testBit (4*j+i) := by
  exact (Nat.testBit_mod_two_pow (m >>> (4*j)) 4 i).trans (by simp [h,Nat.testBit_shiftRight])

def fastMap (a b m : Nat) : Nat :=
  nibTable a b 0 (digit m 0) ||| nibTable a b 1 (digit m 1) |||
  nibTable a b 2 (digit m 2) ||| nibTable a b 3 (digit m 3) |||
  nibTable a b 4 (digit m 4) ||| nibTable a b 5 (digit m 5)

theorem fastMap_bit {a b i m : Nat} (ha:a<24) (hb:b<24) (hi:i<24) :
    (fastMap a b m).testBit (affCode a b i) = m.testBit i := by
  have hd j : digit m j<16 := Nat.mod_lt _ (by decide)
  have nib j (hj:j<6) : (nibTable a b j (digit m j)).testBit (affCode a b i) =
      (decide (i/4=j) && m.testBit i) := by
    rw [nibBit ha hb hj (hd j) hi,digitBit _ _ _ (Nat.mod_lt _ (by decide))]
    by_cases h:i/4=j
    · rw [show 4*j+i%4=i by omega]
    · simp [h]
  simp only [fastMap,Nat.testBit_or,nib 0 (by decide),nib 1 (by decide),nib 2 (by decide),
    nib 3 (by decide),nib 4 (by decide),nib 5 (by decide)]
  have cases : i/4=0 ∨ i/4=1 ∨ i/4=2 ∨ i/4=3 ∨ i/4=4 ∨ i/4=5 := by omega
  rcases cases with h|h|h|h|h|h <;> simp [h]

theorem fastMask_sufficient {a b m p dst : Nat} (ha:a<24) (hb:b<24)
    (h : fastMap a b (clearEnds m p) = dst) :
    ∀ i : Fin 24, insideBit m p i.val = dst.testBit (affCode a b i.val) := by
  intro i
  rw [←h,fastMap_bit ha hb i.isLt,clearBit]

end PalindromeHamiltonian.Certificate
