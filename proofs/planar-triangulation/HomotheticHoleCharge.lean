import Std

/-! Integral part of the barycentric hole charge for positively homothetic
triangles. Coordinates are cyclically ordered. With k = q.total + g and
l = k + g, the original output coordinates are z_i = k - q_{i+2}.
All statements here concern the arithmetic assignment inside one triangle. -/

namespace HomotheticHoleCharge

structure Triple where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def Triple.total (q : Triple) : Nat := q.x + q.y + q.z

def Triple.positive (q : Triple) : Prop := 0 < q.x ∧ 0 < q.y ∧ 0 < q.z

inductive Slot
  | first | second | third
  deriving DecidableEq

/-- Choose the coordinate following the cyclic zero whose predecessor is
positive, or the first coordinate when all three are positive. -/
def chosen (q : Triple) : Slot :=
  if q.x = 0 ∧ 0 < q.z then .second
  else if q.y = 0 ∧ 0 < q.x then .third
  else .first

def smallAt (g : Nat) (q : Triple) : Slot → Triple
  | .first  => ⟨q.x + g, q.y, q.z⟩
  | .second => ⟨q.x, q.y + g, q.z⟩
  | .third  => ⟨q.x, q.y, q.z + g⟩

def largeAt (g : Nat) (q : Triple) : Slot → Triple
  | .first  => ⟨q.y, q.z + g, q.x + g⟩
  | .second => ⟨q.y + g, q.z, q.x + g⟩
  | .third  => ⟨q.y + g, q.z + g, q.x⟩

def small (g : Nat) (q : Triple) := smallAt g q (chosen q)
def large (g : Nat) (q : Triple) := largeAt g q (chosen q)

def readSlot (a : Triple) : Slot :=
  if a.x = 0 then .second else if a.y = 0 then .third else .first

def removeAt (g : Nat) (a : Triple) : Slot → Triple
  | .first  => ⟨a.x - g, a.y, a.z⟩
  | .second => ⟨a.x, a.y - g, a.z⟩
  | .third  => ⟨a.x, a.y, a.z - g⟩

def decode (g : Nat) (a : Triple) := removeAt g a (readSlot a)

theorem slot_recovery (q : Triple) (g : Nat) (hg : 0 < g)
    (hq : 0 < q.total) : readSlot (small g q) = chosen q := by
  obtain ⟨x,y,z⟩ := q
  cases x <;> cases y <;> cases z <;>
    simp_all [readSlot, small, chosen, smallAt, Triple.total] <;> omega

theorem recovers (q : Triple) (g : Nat) (hg : 0 < g) (hq : 0 < q.total) :
    decode g (small g q) = q := by
  unfold decode
  rw [slot_recovery q g hg hq]
  unfold small
  cases chosen q <;> cases q <;> simp [smallAt, removeAt]

theorem charge_injective (q r : Triple) (g : Nat) (hg : 0 < g)
    (hq : 0 < q.total) (hr : 0 < r.total) (h : small g q = small g r) :
    q = r := by
  calc
    q = decode g (small g q) := (recovers q g hg hq).symm
    _ = decode g (small g r) := congrArg (decode g) h
    _ = r := recovers r g hg hr

theorem large_positive (q : Triple) (g : Nat) (hg : 0 < g)
    (hq : 0 < q.total) : (large g q).positive := by
  obtain ⟨x,y,z⟩ := q
  cases x <;> cases y <;> cases z <;>
    simp_all [large, chosen, largeAt, Triple.positive, Triple.total] <;> omega

/-- The two points have the prescribed total degrees and add coordinate by
coordinate to the original integral point of degree k + l. -/
theorem conservation (q : Triple) (g : Nat) :
    let k := q.total + g
    let a := small g q
    let b := large g q
    a.total = k ∧ b.total = k + g ∧
      a.x + b.x = k - q.z ∧ a.y + b.y = k - q.x ∧ a.z + b.z = k - q.y := by
  dsimp only
  unfold small large
  cases chosen q <;> cases q <;> simp [smallAt, largeAt, Triple.total] <;> omega

/-- In a nonintegral fraction class, the three correction slots of capacity
g + e - 2 can be filled with a total of g + 2e - 3 units. -/
theorem fraction_slots (g e : Nat) (hg : 0 < g) (he : 0 < e) :
    let cap := g + e - 2
    let target := g + 2*e - 3
    ∃ s : Triple, s.total = target ∧ s.x ≤ cap ∧ s.y ≤ cap ∧ s.z ≤ cap := by
  let cap := g + e - 2
  let target := g + 2*e - 3
  let x := min cap target
  let y := min cap (target - x)
  refine ⟨⟨x, y, target - x - y⟩, ?_⟩
  dsimp [Triple.total, x, y, cap, target]
  omega

end HomotheticHoleCharge
