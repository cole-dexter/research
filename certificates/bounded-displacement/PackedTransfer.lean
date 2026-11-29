import Std

namespace Displacement

def prime : Nat := 65521
def width : Nat := 24
def laneBase : Nat := 2 ^ width

/-- For a vector with `2^bits` lanes, retain alternate blocks of `block` lanes. -/
def alternatingMask (bits block : Nat) : Nat :=
  ((1 <<< (width * 2^bits)) - 1) / ((1 <<< (width * block)) + 1)

def compact (bits : Nat) (v : Nat) : Nat :=
  ((List.range (bits-1)).foldl (fun x i =>
    (x ||| (x >>> (width * 2^i))) &&& alternatingMask bits (2^(i+1)))
    (v &&& alternatingMask bits 1))

def ones (bits : Nat) : Nat := ((1 <<< (width * 2^bits)) - 1) / (laneBase - 1)

/-- Conditional subtraction of c in each separate lane. All input lanes stay below 2^23. -/
def subtractIf (units c v : Nat) : Nat :=
  let flag := width-1
  let high := (v + ((2^flag - c) * units)) &&& (units <<< flag)
  v - c * (high >>> flag)

def advance (k v : Nat) : Nat :=
  let bits := 2*k
  let odd := compact bits (v >>> width)
  let even := compact bits v
  let sums := (List.range bits).foldl (fun acc j =>
    if j + 1 == k then acc else
    acc + ((odd &&& alternatingMask bits (2^j)) <<< (width * 2^j))) even
  [8,4,2,1].foldl (fun x m => subtractIf (ones bits) (m*prime) x) sums

def boundaryShift (k : Nat) : Nat := width * (2^k - 1)

def checkTerms (k count data : Nat) (v : Nat := 1 <<< boundaryShift k) : Bool :=
  match count with
  | 0 => true
  | n+1 =>
    ((v >>> boundaryShift k) &&& (laneBase-1)) == (data &&& 65535) &&
      checkTerms k n (data >>> 16) (advance k v)

end Displacement
