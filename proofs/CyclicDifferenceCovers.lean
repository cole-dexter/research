import Std

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra

namespace CyclicDifferenceCovers

def IsDifferenceCover {n : Nat} (marks : List (Fin n)) : Prop :=
  ∀ r : Fin n, ∃ x ∈ marks, ∃ y ∈ marks, x - y = r

def checkCover {n : Nat} (marks : List (Fin n)) : Bool :=
  (List.finRange n).all fun r => marks.any fun x => marks.any fun y => x - y == r

theorem checkCover_sound {n : Nat} {marks : List (Fin n)}
    (h : checkCover marks = true) : IsDifferenceCover marks := by
  intro r
  have hr := List.all_eq_true.mp h r (List.mem_finRange r)
  obtain ⟨x, hx, hxy⟩ := List.any_eq_true.mp hr
  obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hxy
  exact ⟨x, hx, y, hy, eq_of_beq he⟩

def marks164 : List (Fin 164) :=
  [2, 20, 28, 51, 57, 66, 71, 87, 90, 131, 132, 134, 144, 148, 159]

theorem cover164 : marks164.length = 15 ∧ marks164.Nodup ∧ IsDifferenceCover marks164 :=
  ⟨rfl, by decide, checkCover_sound (by decide)⟩

def marks165 : List (Fin 165) :=
  [3, 13, 15, 18, 58, 63, 75, 81, 94, 119, 127, 128, 141, 148, 152]

theorem cover165 : marks165.length = 15 ∧ marks165.Nodup ∧ IsDifferenceCover marks165 :=
  ⟨rfl, by decide, checkCover_sound (by decide)⟩

def marks167 : List (Fin 167) :=
  [4, 32, 58, 62, 70, 83, 103, 105, 116, 123, 132, 133, 139, 142, 147]

theorem cover167 : marks167.length = 15 ∧ marks167.Nodup ∧ IsDifferenceCover marks167 :=
  ⟨rfl, by decide, checkCover_sound (by decide)⟩

def marks169 : List (Fin 169) :=
  [1, 2, 3, 6, 13, 22, 31, 39, 44, 66, 100, 117, 123, 132, 146]

theorem cover169 : marks169.length = 15 ∧ marks169.Nodup ∧ IsDifferenceCover marks169 :=
  ⟨rfl, by decide, checkCover_sound (by decide)⟩

def marks171 : List (Fin 171) :=
  [0, 1, 4, 16, 38, 43, 57, 64, 85, 95, 114, 139, 152, 163, 169]

theorem cover171 : marks171.length = 15 ∧ marks171.Nodup ∧ IsDifferenceCover marks171 :=
  ⟨rfl, by decide, checkCover_sound (by decide)⟩

end CyclicDifferenceCovers
