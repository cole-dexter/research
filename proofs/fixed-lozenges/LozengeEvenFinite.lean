import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The finite part of the sharp stabilization proof for even lozenge columns.
The k-th coefficient of a boundary state occupies 96 bits. There are at most
198 candidate edges, and C(198,20) < 2^96 bounds every retained coefficient.
The interleaved frontier has one bit per upward triangle on a diagonal.
When processing position x, old bit x+1 refers to the old diagonal and
positions x and x+1 become the neighbors on the new diagonal. The four
terms in row correspond to leaving the downward triangle unmatched or
matching it to each available upward neighbor. Retired states are summed.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
-/
namespace LozengeEvenFinite

-- The k-th coefficient occupies 96 bits; each boundary state has 21 coefficients.
def width := 96*21

def replicateBlock (block bits : ℕ) : ℕ → ℕ
  | 0 => block
  | d+1 => let b := replicateBlock block bits d; b ||| (b <<< (bits*2^d))

def lowMask (dim bit : ℕ) :=
  let w := width*2^bit
  replicateBlock ((1 <<< w)-1) (2*w) (dim-bit-1)

/-- Insert an empty least-significant bit into every mask index. -/
def dilate (dim f : ℕ) :=
  (List.range dim).reverse.foldl (fun v j =>
    let low := v &&& lowMask (dim+1) j
    low ||| ((v-low) <<< (width*2^j))) f

def row (dim f : ℕ) :=
  let size := dim+1
  let degrees := replicateBlock ((1 <<< (96*20))-1) width size
  let bumped := fun w => (w &&& degrees) <<< 96
  (List.range dim).foldl (fun w x =>
    let old := w &&& lowMask size (x+1)
    let all := old + ((w-old) >>> (width*2^(x+1)))
    all + bumped old + ((bumped all) <<< (width*2^(x+1))) +
      ((bumped (all &&& lowMask size x)) <<< (width*2^x))) (dilate dim f)

/-- Sum the disjoint matching contributions of all boundary states. -/
def collect (dim f : ℕ) :=
  (List.range dim).reverse.foldl (fun u i =>
    let shift := width*2^i
    (u &&& ((1 <<< shift)-1)) + (u >>> shift)) f

def rows : List ℕ :=
  let fs := (List.range 11).scanl (fun w i => row (i+1) w) 1
  1 :: fs.zipIdx.map (fun a => collect (a.2+1) a.1)

def getCoeff (w k : ℕ) : ℤ := ((w >>> (96*k)) % (1 <<< 96) : ℕ)

def powerSeq (w : ℕ) (K : ℕ) : List ℤ :=
  (List.range K).foldl (fun q i =>
    let k := i+1
    let sum := ((List.range i).map fun l => (-1:ℤ)^l*q[l+1]!*getCoeff w (i-l)).sum
    q ++ [(-1:ℤ)^i*((k:ℤ)*getCoeff w k-sum)]) [0]

def discrepancyData : List ℤ :=
  let Q := rows.map fun w => powerSeq w 20
  let top : ℕ → ℕ → ℤ := fun j r => (Q[r+2]!)[j]! - 3*(Q[r+1]!)[j]! + 3*(Q[r]!)[j]! - (Q[r-1]!)[j]!
  (List.range 10).map fun i =>
    let r := i+1
    ((3*(r-1).choose 2 : ℕ) : ℤ)*(top (2*r-1) r / ((2*r-1 : ℕ) : ℤ)) - top (2*r) r/((2*r : ℕ):ℤ)

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem digit_capacity : Nat.choose 198 20 < 2^96 := by decide +kernel

theorem small_discrepancies : discrepancyData = [-3,-30,-208,-900,-2820,-6548,-9012,11532,148748,738828] := by
  decide +kernel

/-- Cross-multiplied version of the strict inequality used at every r ≥ 11. -/
theorem large_dominance (r : ℕ) (hr : 11 ≤ r) :
    2 * (6*(2*r-1)*r*(r-1)+4*(r+1)*(r+2)) <
      3*(r-1)*(r-2)*r*(r-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 2*(11+n)-1=21+2*n by omega,
      show 11+n-1=10+n by omega,show 11+n-2=9+n by omega]
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4)]

end LozengeEvenFinite
