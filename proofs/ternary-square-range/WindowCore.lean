import Std

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace TernaryRange

def forbidden : Nat → Nat → Bool
  | 0, _ => false
  | k+1, n => n%3 == 2 || forbidden k (n/3)

def crossing (limit R lo hi v : Nat) : Bool :=
  if lo ≤ v ∧ v ≤ hi then
    let e := R/v
    if (e-v)%2 = 1 then true else
    let z := (e-v)/2
    forbidden limit (z*z)
  else true

/-- Exhaustively branch on each prime occurrence. The current prefix v
can only grow by a factor dividing unassigned. Outside the interval,
neither subtree can yield a candidate. -/
def verifyWindow (limit R lo hi : Nat) : List Nat → Nat → Nat → Bool
  | [], v, _ => crossing limit R lo hi v
  | p::ps, v, unassigned =>
    if hi < v ∨ v*unassigned < lo then true else
      verifyWindow limit R lo hi ps v (unassigned/p) &&
      verifyWindow limit R lo hi ps (v*p) (unassigned/p)


/-- Subproblems can be kernel-checked separately and then joined, preserving
the checker used in the soundness theorem. -/
theorem verifyWindow_join (L R lo hi p : Nat) (ps : List Nat) (a rem : Nat)
    (left : verifyWindow L R lo hi ps a (rem/p) = true)
    (right : verifyWindow L R lo hi ps (a*p) (rem/p) = true) :
    verifyWindow L R lo hi (p::ps) a rem = true := by
  simp [verifyWindow,left,right]

end TernaryRange
