import Std

/-!
Finite geometry used in the uniform parity-plane bound.
A code word is encoded by the base-three digits for its first three sites.
The fourth is the additive inverse of their sum modulo three.
-/
namespace WernerParityBall

def digits (u : Nat) : List Nat :=
  let x := u / 9 % 3
  let y := u / 3 % 3
  let z := u % 3
  [x, y, z, (9 - (x + y + z)) % 3]

def distance (x y : Nat) : Nat :=
  ((digits x).zip (digits y)).countP fun p => p.1 != p.2

def ball (u : Nat) : List Nat :=
  (List.range 27).filter fun v => distance u v ≤ 2

/-- Translation in the ternary code takes the first center to the zero word. -/
theorem origin_size : (ball 0).length = 13 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem intersections_at_origin :
    ((List.range 27).drop 1).all (fun u =>
      let k := ((ball 0).filter fun v => (ball u).contains v).length
      k == 4 || k == 6 || k == 7) = true := by decide

#print axioms origin_size
#print axioms intersections_at_origin
end WernerParityBall
