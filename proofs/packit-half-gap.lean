import Std

/-!
# Perfect PackIt! games with half the moves expanded

Co-authors and owners are Cole Dexter and GPT 6.2 Astra.
This proves Question (2) in Section 5 of Garrison, Heule and Subercaseaux,
PackIt! Gamified Rectangle Packing (FUN 2024). The main theorem is
PackIt.half_gap_perfect.
-/

namespace PackIt

private def doubleList (xs : List Nat) := xs ++ xs

private def Rows (pieces : List Nat) (k w : Nat) : Prop :=
  ∃ rows : List (List Nat), rows.length = k ∧ (∀ row ∈ rows, row.sum = w) ∧
    rows.flatten.Perm pieces

private theorem zip_count {α β : Type} (f : α → β → List Nat)
    (as : α → List Nat) (bs : β → List Nat)
    (hf : ∀ a b, f a b = as a ++ bs b) (x : Nat) (l : List α) (r : List β)
    (hlen : l.length = r.length) :
    ((l.zipWith f r).flatten).count x = (l.flatMap as).count x + (r.flatMap bs).count x := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have h := ih r (by simpa using hlen)
      simp only [List.zipWith_cons_cons,List.flatten_cons,List.flatMap_cons,List.count_append,hf] at *
      omega

private theorem band (a n : Nat) :
    Rows (doubleList (List.range' a n)) n (2*a+n-1) := by
  let xs := List.range' a n
  let rows := xs.zipWith (fun i j => [i,j]) xs.reverse
  refine ⟨rows, by simp [rows,xs], ?_, ?_⟩
  · intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    have hi' : i < n := by simpa [rows,xs] using hi
    simp only [rows, xs, List.getElem_zipWith, List.getElem_reverse, List.getElem_range',
      List.length_range', Nat.one_mul, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · apply List.perm_iff_count.mpr
    intro x
    have h := zip_count (fun i j => [i,j]) (fun i => [i]) (fun j => [j])
      (fun _ _ => rfl) x xs xs.reverse (by simp)
    simpa [rows, doubleList, xs, List.count_append] using h

private theorem stack {p q : List Nat} {k l w : Nat} (hp : Rows (doubleList p) k w)
    (hq : Rows (doubleList q) l w) : Rows (doubleList (p ++ q)) (k+l) w := by
  obtain ⟨rs, hr, hsr, hpr⟩ := hp
  obtain ⟨ts, ht, hst, hpt⟩ := hq
  refine ⟨rs ++ ts, by simp [hr,ht], ?_, ?_⟩
  · simpa [List.mem_append] using fun row => fun h => Or.elim h (hsr row) (hst row)
  · apply List.perm_iff_count.mpr
    intro x
    have h1 := hpr.count_eq x
    have h2 := hpt.count_eq x
    simp only [List.flatten_append, doubleList, List.count_append] at *
    omega

private theorem widen {p q : List Nat} {k u v : Nat} (hp : Rows (doubleList p) k u)
    (hq : Rows (doubleList q) k v) : Rows (doubleList (p ++ q)) k (u+v) := by
  obtain ⟨rs, hr, hsr, hpr⟩ := hp
  obtain ⟨ts, ht, hst, hpt⟩ := hq
  let rows := rs.zipWith (· ++ ·) ts
  refine ⟨rows, by simp [rows,hr,ht], ?_, ?_⟩
  · intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    simp only [rows,List.getElem_zipWith,List.sum_append]
    rw [hsr _ (List.getElem_mem ..), hst _ (List.getElem_mem ..)]
  · apply List.perm_iff_count.mpr
    intro x
    have h1 := hpr.count_eq x
    have h2 := hpt.count_eq x
    have h3 := zip_count (· ++ ·) id id (fun _ _ => rfl) x rs ts (by omega)
    simp only [List.flatMap_id, doubleList, List.count_append] at *
    change (List.zipWith _ rs ts).flatten.count x = _
    omega



private theorem singlePair (s : Nat) : Rows (doubleList [s]) 2 s := by
  exact ⟨[[s],[s]], rfl, by simp, List.Perm.refl _⟩

private theorem partitionAux (s k w : Nat) (hsw : s ≤ w) (area : k*w = s*(s+1)) :
    Rows (doubleList (List.range' 1 s)) k w := by
  induction s using Nat.strongRecOn generalizing k w with
  | ind s ih =>
    by_cases hs : s = 0
    · subst s
      by_cases hk : k = 0
      · subst k; exact ⟨[], rfl, by simp, by simp [doubleList]⟩
      · have hw : w = 0 := by
          exact (Nat.mul_eq_zero.mp (by simpa using area)).resolve_left hk
        subst w
        refine ⟨List.replicate k [], by simp, ?_, ?_⟩
        · simp
        · induction k with
          | zero => simp [doubleList]
          | succ k ih => simp [List.replicate_succ, doubleList]
    have hk : 0 < k := by
      cases k with
      | zero =>
        have hz : s*(s+1) = 0 := by simpa using area.symm
        grind
      | succ k => omega
    have hw : 0 < w := by omega
    by_cases equal : w = s
    · subst w
      have hkval : k = s+1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) (by grind)
      let r := s-1
      have hrs : r+1=s := by omega
      have smalls : Rows (doubleList (List.range' 1 r)) r s := by
        have hb := band 1 r
        rw [show 2*1+r-1=s by omega] at hb
        exact hb
      have packed := stack smalls (singlePair s)
      have rangeEq : List.range' 1 r ++ [s] = List.range' 1 s := by
        rw [← hrs, List.range'_1_concat]; simp [Nat.add_comm]
      rw [rangeEq] at packed
      rwa [show r+2=k by omega] at packed
    by_cases large : 2*s < w
    · have hks : 2*k ≤ s := by
        apply Classical.byContradiction
        intro hn
        have h1 := Nat.mul_le_mul_left s (by omega : s+1 ≤ 2*k)
        have h2 := Nat.mul_lt_mul_of_pos_left large hk
        grind
      let r := s-k
      let b := 2*(1+r)+k-1
      have splitS : s = r+k := by omega
      have prod : s*(s+1) = r*(r+1) + k*b := by dsimp [b]; grind
      have ble : b ≤ w := Nat.le_of_mul_le_mul_left (by omega : k*b ≤ k*w) hk
      let v := w-b
      have splitW : w=v+b := by omega
      have subArea : k*v = r*(r+1) := by grind
      have subWidth : r ≤ v := Nat.le_of_mul_le_mul_left (by
        have aux := Nat.mul_le_mul_right r (by omega : k ≤ r+1)
        grind) hk
      have base := ih r (by omega) k v subWidth subArea
      have packed := widen base (band (1+r) k)
      rw [List.range'_append_1, ← splitS] at packed
      exact splitW ▸ packed
    · let r := w-s-1
      let b := s-r
      have splitS : s=r+b := by omega
      have splitW : w=s+r+1 := by omega
      have prod : s*(s+1) = r*(r+1) + b*w := by grind
      have ble : b≤k := Nat.le_of_mul_le_mul_right (by omega : b*w ≤ k*w) hw
      let j := k-b
      have splitK : k=j+b := by omega
      have subArea : j*w = r*(r+1) := by grind
      have base := ih r (by omega) j w (by omega) subArea
      have outer : Rows (doubleList (List.range' (1+r) b)) b w := by
        have hb := band (1+r) b
        rwa [show 2*(1+r)+b-1=w by omega] at hb
      have packed := stack base outer
      rw [List.range'_append_1, ← splitS, ← splitK] at packed
      exact packed

/-- Two copies of the integers from one through s fit into equal-sum rows
whenever the total width is right and the largest piece fits in one row. -/
theorem double_partition (s k w : Nat) (_hk : 0 < k) (hsw : s ≤ w)
    (harea : k*w = s*(s+1)) :
    ∃ rows : List (List Nat), rows.length = k ∧ (∀ row ∈ rows, row.sum = w) ∧
      rows.flatten.Perm (List.range' 1 s ++ List.range' 1 s) :=
  partitionAux s k w hsw harea

end PackIt

namespace PackIt

/-- Coordinates refer to the lower left cell. Both upper bounds are exclusive. -/
structure Rectangle where
  x : Nat
  y : Nat
  width : Nat
  height : Nat
deriving DecidableEq, Repr

def Rectangle.area (r : Rectangle) := r.width * r.height

def Rectangle.contains (r : Rectangle) (u v : Nat) : Bool :=
  decide (r.x ≤ u ∧ u < r.x + r.width ∧ r.y ≤ v ∧ v < r.y + r.height)

/-- Counting placements at each cell gives exact coverage and excludes overlap
    between any two turns. A count of zero outside the board also checks containment. -/
def Covers (moves : List Rectangle) (board : Rectangle) : Prop :=
  ∀ u v : Nat, moves.countP (fun r => r.contains u v) =
    if board.contains u v then 1 else 0

/-- Legal turns counted from one. -/
def LegalFrom (t : Nat) : List Nat → Prop
  | [] => True
  | a :: as => (a = t ∨ a = t + 1) ∧ LegalFrom (t + 1) as

def PerfectGame (width height turns : Nat) : Prop :=
  ∃ moves : List Rectangle, moves.length = turns ∧
    LegalFrom 1 (moves.map Rectangle.area) ∧ Covers moves ⟨0, 0, width, height⟩

private def rowTiles (x y dx dy : Nat) : List Nat → List Rectangle
  | [] => []
  | a :: rest => ⟨x, y, a*dx, dy⟩ :: rowTiles (x + a*dx) y dx dy rest

private def boardTiles (y dx dy : Nat) : List (List Nat) → List Rectangle
  | [] => []
  | row :: rest => rowTiles 0 y dx dy row ++ boardTiles (y+dy) dx dy rest

private theorem row_covers (x y dx dy : Nat) (row : List Nat) :
    Covers (rowTiles x y dx dy row) ⟨x,y,row.sum*dx,dy⟩ := by
  induction row generalizing x with
  | nil =>
    simp [Covers, rowTiles, Rectangle.contains]
    omega
  | cons a rest ih =>
    intro u v
    rw [rowTiles, List.countP_cons, ih (x+a*dx) u v]
    simp only [Rectangle.contains, decide_eq_true_eq, List.sum_cons, Nat.add_mul]
    split <;> split <;> split <;> omega

private theorem board_covers (y dx dy w : Nat) (rows : List (List Nat))
    (hw : ∀ r ∈ rows, r.sum = w) :
    Covers (boardTiles y dx dy rows) ⟨0,y,w*dx,rows.length*dy⟩ := by
  induction rows generalizing y with
  | nil => simp [Covers, boardTiles, Rectangle.contains]
  | cons row rest ih =>
    intro u v
    have hr := hw row (by simp)
    have hrest : ∀ r ∈ rest, r.sum = w := fun r h => hw r (by simp [h])
    rw [boardTiles, List.countP_append, row_covers 0 y dx dy row u v,
      ih (y+dy) hrest u v, hr]
    simp only [Rectangle.contains, decide_eq_true_eq, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> split <;> split <;> omega

private theorem row_areas (x y dx dy : Nat) (row : List Nat) (hd : dx*dy=2) :
    (rowTiles x y dx dy row).map Rectangle.area = row.map (fun a => a*2) := by
  induction row generalizing x with
  | nil => rfl
  | cons a rest ih => simp [rowTiles, Rectangle.area, Nat.mul_assoc, hd, ih]

private theorem board_areas (y dx dy : Nat) (rows : List (List Nat)) (hd : dx*dy=2) :
    (boardTiles y dx dy rows).map Rectangle.area = rows.flatten.map (fun a => a*2) := by
  induction rows generalizing y with
  | nil => rfl
  | cons row rest ih => simp [boardTiles, row_areas, hd, ih]

private theorem reorder_map {α β : Type} (f : α → β) {as bs : List β}
    (h : as.Perm bs) (xs : List α) (he : xs.map f = as) :
    ∃ ys : List α, xs.Perm ys ∧ ys.map f = bs := by
  induction h generalizing xs with
  | nil =>
    cases xs <;> simp_all
  | cons a hp ih =>
    cases xs with
    | nil => simp at he
    | cons x tail =>
      obtain ⟨hx, ht⟩ := List.cons.inj he
      obtain ⟨newTail, hperm, hmap⟩ := ih tail ht
      exact ⟨x :: newTail, hperm.cons x, by simp [hx, hmap]⟩
  | swap a b tail =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      cases xs with
      | nil => simp at he
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at he
        exact ⟨y :: x :: ys, List.Perm.swap _ _ _, by simp [he]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨mid, h₁, hm⟩ := ih₁ xs he
    obtain ⟨ys, h₂, hy⟩ := ih₂ mid hm
    exact ⟨ys, h₁.trans h₂, hy⟩

private def doubled : List Nat → List Nat
  | [] => []
  | a :: rest => a :: a :: doubled rest

private theorem doubled_perm (xs : List Nat) : (xs ++ xs).Perm (doubled xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    change (a :: (xs ++ a :: xs)).Perm (a :: a :: doubled xs)
    exact (List.perm_middle.trans (ih.cons a)).cons a

private theorem legal_doubled (b s : Nat) :
    LegalFrom (2*b+1) ((doubled (List.range' (b+1) s)).map (fun a => a*2)) := by
  induction s generalizing b with
  | zero => trivial
  | succ s ih =>
    simp only [List.range'_succ, doubled, List.map_cons, LegalFrom]
    exact ⟨Or.inr (by omega), Or.inl (by omega), by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using ih (b+1)⟩

private theorem doubled_length (xs : List Nat) : (doubled xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [doubled, ih, Nat.mul_add]

/-- A partition of two copies of the first s positive integers into rows of
    sum w gives a game after stretching either coordinate by two. -/
theorem perfect_of_rows (s k w dx dy : Nat) (hd : dx*dy = 2)
    (rows : List (List Nat)) (hk : rows.length=k) (hw : ∀ row ∈ rows, row.sum=w)
    (hp : rows.flatten.Perm (List.range' 1 s ++ List.range' 1 s)) :
    PerfectGame (w*dx) (k*dy) (2*s) := by
  let rs := boardTiles 0 dx dy rows
  have perms := (hp.trans (doubled_perm _)).map (fun a => a*2)
  obtain ⟨moves, hr, hm⟩ := reorder_map Rectangle.area perms rs (board_areas _ _ _ _ hd)
  refine ⟨moves, ?_, ?_, ?_⟩
  · simpa [doubled_length] using congrArg List.length hm
  · rw [hm]
    exact legal_doubled 0 s
  · intro u v
    rw [← hr.countP_eq, ← hk]
    exact board_covers _ _ _ _ rows hw u v

def Rectangle.transpose (r : Rectangle) : Rectangle := ⟨r.y, r.x, r.height, r.width⟩

/-- Swapping the board axes gives a perfect game on the transposed board. -/
theorem PerfectGame.transpose {w h t : Nat} (hg : PerfectGame w h t) : PerfectGame h w t := by
  obtain ⟨ms, hlen, hlegal, hcover⟩ := hg
  refine ⟨ms.map Rectangle.transpose, by simpa using hlen, ?_, ?_⟩
  · have hm : (ms.map Rectangle.transpose).map Rectangle.area = ms.map Rectangle.area := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro r _
      exact Nat.mul_comm r.height r.width
    rwa [hm]
  · intro u v
    rw [List.countP_map]
    have f : ((fun r => r.contains u v) ∘ Rectangle.transpose) = (fun r => r.contains v u) := by
      funext r
      simp only [Function.comp_apply, Rectangle.transpose, Rectangle.contains]
      congr 1
      apply propext
      omega
    rw [f, hcover v u]
    simp [Rectangle.contains, and_comm]

end PackIt

namespace PackIt

/-- The longer side of a half-board can accommodate a strip of width s. -/
private theorem fits_longer (a b s : Nat) (hle : a ≤ b) (harea : a*b = s*(s+1)) : s ≤ b := by
  by_cases h : b < s
  · exfalso
    have h₁ := Nat.mul_le_mul_right b hle
    have h₂ := Nat.mul_le_mul_right b (Nat.le_of_lt h)
    have h₃ := Nat.mul_lt_mul_of_pos_left (by omega : b < s+1) (by omega : 0 < s)
    omega
  · omega

private theorem double_first (a b s : Nat) (ha : 0 < a) (hb : 0 < b)
    (harea : a*b = s*(s+1)) : PerfectGame (2*a) b (2*s) := by
  by_cases hab : a ≤ b
  · obtain ⟨rows, hlen, hw, hp⟩ := double_partition s a b ha (fits_longer a b s hab harea) harea
    have hg := perfect_of_rows s a b 1 2 (by decide) rows hlen hw hp
    simpa [Nat.mul_comm] using hg.transpose
  · have hba : b*a = s*(s+1) := Nat.mul_comm a b ▸ harea
    obtain ⟨rows, hlen, hw, hp⟩ := double_partition s b a hb (fits_longer b a s (by omega) hba) hba
    have hg := perfect_of_rows s b a 2 1 (by decide) rows hlen hw hp
    simpa [Nat.mul_comm] using hg

/-- Every board of positive dimensions and area 2s(s+1) admits an explicit type
    of perfect game: expansion occurs at precisely the odd-numbered turns. -/
theorem half_gap_area (m n s : Nat) (hm : 0 < m) (hn : 0 < n)
    (harea : m*n = 2*(s*(s+1))) : PerfectGame m n (2*s) := by
  by_cases he : m % 2 = 0
  · obtain ⟨a, h⟩ : ∃ a, m = 2*a := ⟨m/2, by omega⟩
    subst m
    rw [Nat.mul_assoc] at harea
    exact double_first a n s (by omega) hn (by omega)
  · have hpar : (m % 2 * (n % 2)) % 2 = 0 := by
      rw [← Nat.mul_mod, harea]
      omega
    have hnEven : n % 2 = 0 := by
      rw [show m % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod] at hpar
      exact hpar
    obtain ⟨b, h⟩ : ∃ b, n = 2*b := ⟨n/2, by omega⟩
    subst n
    rw [Nat.mul_comm m _, Nat.mul_assoc] at harea
    exact (double_first b m s (by omega) hm (by omega)).transpose

/-- Question (2) of Garrison, Heule and Subercaseaux (2024).
    If K is the largest triangular index that fits in the board and the gap
    between its area and that triangular number equals exactly K/2, there
    is a perfect PackIt! game. The lower triangular bound already suffices. -/
theorem perfect_of_half_gap (m n K : Nat) (hm : 0 < m) (hn : 0 < n)
    (hfit : K*(K+1)/2 ≤ m*n) (hhalf : 2*(m*n - K*(K+1)/2) = K) :
    PerfectGame m n K := by
  let s := m*n - K*(K+1)/2
  have hK : K = 2*s := hhalf.symm
  have htotal : m*n = K*(K+1)/2 + s := by dsimp [s]; omega
  rw [hK] at htotal ⊢
  have htri : 2*s*(2*s+1)/2 = s*(2*s+1) := by rw [Nat.mul_assoc]; omega
  rw [htri] at htotal
  apply half_gap_area m n s hm hn
  grind

end PackIt

namespace PackIt

/-- Area of unexpanded turns one through t. -/
def triangular : Nat → Nat
  | 0 => 0
  | t+1 => triangular t + t + 1

private theorem twice_triangular (t : Nat) : 2*triangular t = t*(t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [triangular]; grind

/-- K for a board with the specified number of cells. -/
def turnCount : Nat → Nat
  | 0 => 0
  | n+1 => let k := turnCount n
           if triangular (k+1) ≤ n+1 then k+1 else k

/-- K is the index of the last triangular number at most the board area. -/
theorem turnCount_spec (n : Nat) :
    triangular (turnCount n) ≤ n ∧ n < triangular (turnCount n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [turnCount]
    split
    · rename_i h
      constructor
      · exact h
      · change n + 1 < triangular (turnCount n + 1) + (turnCount n + 1) + 1
        omega
    · omega

/-- The number of unit expansions needed to bring the minimum area to the board area. -/
def gap (n : Nat) := n - triangular (turnCount n)

/-- The half-gap question of Garrison, Heule and Subercaseaux (FUN 2024,
Section 5, question 2), using their board-dependent turn count and gap. -/
theorem half_gap_perfect (m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (half : 2 * gap (m*n) = turnCount (m*n)) :
    PerfectGame m n (turnCount (m*n)) := by
  have ht := twice_triangular (turnCount (m*n))
  have triEq : turnCount (m*n) * (turnCount (m*n) + 1) / 2 =
      triangular (turnCount (m*n)) := by omega
  apply perfect_of_half_gap m n _ hm hn
  · rw [triEq]
    exact (turnCount_spec _).1
  · rwa [triEq]

end PackIt
