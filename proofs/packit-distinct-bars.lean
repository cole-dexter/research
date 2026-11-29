import Std

/-! Constructive proof of the sufficiency direction of Theorem 1 of Ando, Gervacio and Kano,
Discrete Mathematics 82 (1990), 7–11. Co-authors and owners of this
formalization: Cole Dexter and GPT 6.2 Astra. -/

namespace PackItWide

/-- Choose pairs of common sum w from the two ends of a consecutive
interval. The remaining g labels form an explicitly identified interval. -/
theorem complementaryPairs (k a g w : Nat) (hw : w+1 = 2*a+2*k+g) :
    ∃ rows : List (List Nat), rows.length = k ∧
      (∀ row ∈ rows, row.sum = w) ∧
      (rows.flatten ++ List.range' (a+k) g).Perm (List.range' a (2*k+g)) := by
  induction k generalizing a with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨rows,hlen,hs,hperm⟩ := ih (a+1) (by omega)
    let e := a+2*k+g+1
    have he : a+e = w := by dsimp [e]; omega
    refine ⟨[a,e] :: rows,by simp [hlen],?_,?_⟩
    · intro row hrow
      rcases List.mem_cons.mp hrow with rfl | h
      · simpa using he
      · exact hs _ h
    · have htail : (List.range' (a+1) (2*k+g) ++ [e]) =
          List.range' (a+1) (2*k+g+1) := by
        have h := List.range'_append_1 (s := a+1) (m := 2*k+g) (n := 1)
        simpa [e, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      have hflip : (e :: List.range' (a+1) (2*k+g)).Perm
          (List.range' (a+1) (2*k+g) ++ [e]) := (List.perm_append_singleton _ _).symm
      have p := (hperm.cons e).trans hflip
      rw [htail] at p
      rw [show 2*(k+1)+g = (2*k+g+1)+1 by omega, List.range'_succ]
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using p.cons a

/-- The required row partition whenever the target is at most the
largest label plus one. Each row has one or two entries. -/
theorem constantSumSmall (n h w : Nat) (hh : 0 < h) (hw : 0 < w)
    (hmin : 2*h ≤ w+1) (harea : 2*(h*w) ≤ n*(n+1)) (hs : w ≤ n+1) :
    ∃ (rows : List (List Nat)) (unused : List Nat),
      rows.length = h ∧ (∀ row ∈ rows, row.sum = w) ∧
      (rows.flatten ++ unused).Perm (List.range' 1 n) := by
  by_cases hn : w ≤ n
  · let k := h-1
    let g := w-1-2*k
    have hk : k+1 = h := by dsimp [k]; omega
    have hlen : 2*k+g = w-1 := by dsimp [g]; omega
    obtain ⟨rows,hl,hr,hp⟩ := complementaryPairs k 1 g w (by omega)
    have hfull : List.range' 1 (w-1) ++ [w] = List.range' 1 w := by
      have h' := List.range'_append_1 (s := 1) (m := w-1) (n := 1)
      simpa [show 1+(w-1)=w by omega, show w-1+1=w by omega] using h'
    rw [hlen] at hp
    have p := (hp.cons w).trans (List.perm_append_singleton _ _).symm
    rw [hfull] at p
    let suffix := List.range' (1+w) (n-w)
    refine ⟨[w] :: rows, List.range' (1+k) g ++ suffix,by simp [hl,hk],?_,?_⟩
    · intro row hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp
      · exact hr _ hm
    · have p' := p.append_right suffix
      simpa [suffix, List.append_assoc, show w+(n-w)=n by omega] using p'
  · have hn' : w = n+1 := by omega
    have hb : 2*h ≤ n := by
      apply Nat.le_of_mul_le_mul_right (c := n+1) _ (by omega)
      simpa [hn',Nat.mul_assoc] using harea
    let g := n-2*h
    have hlen : 2*h+g = n := by dsimp [g]; omega
    obtain ⟨rows,hl,hr,hp⟩ := complementaryPairs h 1 g w (by omega)
    exact ⟨rows,List.range' (1+h) g,hl,hr,hlen ▸ hp⟩

private theorem joinRows (as bs : List (List Nat)) {u v : Nat}
    (hl : as.length = bs.length) (ha : ∀ a ∈ as, a.sum = u)
    (hb : ∀ b ∈ bs, b.sum = v) :
    ∃ cs : List (List Nat), cs.length = as.length ∧
      (∀ c ∈ cs, c.sum = u+v) ∧ cs.flatten.Perm (as.flatten ++ bs.flatten) := by
  induction as generalizing bs with
  | nil =>
    have : bs = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst bs
    exact ⟨[],rfl,by simp,by simp⟩
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      obtain ⟨cs,hlen,hs,hperm⟩ := ih bs (by simpa using hl)
        (fun x hx => ha _ (by simp [hx])) (fun x hx => hb _ (by simp [hx]))
      refine ⟨(a++b) :: cs,by simp [hlen],?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [List.sum_append, ha a (List.Mem.head _), hb b (List.Mem.head _)]
        · exact hs _ hc
      · have hswap := List.perm_append_comm_assoc b as.flatten bs.flatten
        simpa [List.append_assoc] using
          ((hperm.append_left b).trans hswap).append_left a

/-- The large-target step of the constant-sum construction. Add the next
2h labels in complementary pairs to any h rows, leaving unused labels alone. -/
theorem constantSumExtend (n h w : Nat)
    (old : ∃ (rows : List (List Nat)) (unused : List Nat),
      rows.length = h ∧ (∀ row ∈ rows, row.sum = w) ∧
      (rows.flatten ++ unused).Perm (List.range' 1 n)) :
    ∃ (rows : List (List Nat)) (unused : List Nat),
      rows.length = h ∧ (∀ row ∈ rows, row.sum = w+(2*n+2*h+1)) ∧
      (rows.flatten ++ unused).Perm (List.range' 1 (n+2*h)) := by
  obtain ⟨old,unused,hlen,hrow,hperm⟩ := old
  obtain ⟨pairs,hl',hr',hp'⟩ := complementaryPairs h (1+n) 0 (2*n+2*h+1) (by omega)
  have hpair : pairs.flatten.Perm (List.range' (1+n) (2*h)) := by simpa using hp'
  obtain ⟨joined,hj,hs,hp⟩ := joinRows old pairs (by omega) hrow hr'
  refine ⟨joined,unused,hj.trans hlen,hs,?_⟩
  have swap := (List.perm_append_comm (l₁ := pairs.flatten) (l₂ := unused)).append_left old.flatten
  simpa [List.append_assoc] using (hp.append_right unused).trans <|
    (by simpa [List.append_assoc] using swap : (old.flatten++pairs.flatten)++unused |>.Perm ((old.flatten++unused)++pairs.flatten)).trans (hperm.append hpair)

theorem evenResidualBounds (n h v : Nat) (hv : n+2 ≤ 2*v) (hbelow : v < n)
    (hclose : n < 4*h) (hnlo : 2*h ≤ n+1) (harea : 2*(h*(2*v)) ≤ n*(n+1))
    (hneed : n-v < h) :
    0 < 2*v-n-1 ∧ 2*v-n-1 < n ∧ 0 < 2*(h-(n-v))-1 ∧
    2*(2*(h-(n-v))-1) ≤ v+1 ∧
    2*((2*(h-(n-v))-1)*v) ≤ (2*v-n-1)*(2*v-n-1+1) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · let c := 4*h-n
    let e := 3*n+3-4*h
    have hc : 4*h=n+c := by omega
    have he : 3*n+3=4*h+e := by omega
    have factored : 3*(n*(n+1)) + c*e + 16*(h*h) = 16*h*n+12*h := by grind
    have triple := Nat.mul_le_mul_left 3 harea
    have target : (4*h)*(3*v+4*h) ≤ (4*h)*(4*n+3) := by grind
    have hcanc := Nat.le_of_mul_le_mul_left target (by omega : 0<4*h)
    omega
  · let r := 2*v-n-1
    let j := 2*(h-(n-v))-1
    let t := n-v
    have eqn : n = r+2*t+1 := by omega
    have eqv : v = r+t+1 := by omega
    have eqh : 2*h = j+2*t+1 := by omega
    have he : n*(n+1) + 2*(j*v) = r*(r+1) + 2*(h*(2*v)) := by grind
    change 2*(j*v) ≤ r*(r+1)
    omega

end PackItWide
namespace PackItWide
private abbrev Arr (a n h w : Nat) : Prop :=
  ∃ (rows : List (List Nat)) (unused : List Nat), rows.length = h ∧
    (∀ row ∈ rows, row.sum = w) ∧ (rows.flatten ++ unused).Perm (List.range' a n)

private theorem fewerRows {a n h w j : Nat} (hp : Arr a n h w) (hj : j ≤ h) :
    Arr a n j w := by
  obtain ⟨rs,us,hl,hs,hp⟩ := hp
  refine ⟨rs.take j,(rs.drop j).flatten ++ us,by simp [hl,Nat.min_eq_left hj],?_,?_⟩
  · intro row hm
    exact hs _ (List.mem_of_mem_take hm)
  · have split : (rs.take j).flatten ++ (rs.drop j).flatten = rs.flatten := by
      rw [← List.flatten_append,List.take_append_drop]
    simpa [← List.append_assoc,split] using hp

private theorem combineIntervals {a m n j h w : Nat}
    (left : Arr a m j w) (right : Arr (a+m) n h w) : Arr a (m+n) (j+h) w := by
  obtain ⟨r,u,hr,hs,hp⟩ := left
  obtain ⟨t,v,ht,hd,hq⟩ := right
  refine ⟨r++t,u++v,by simp [hr,ht],?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (hs _) (hd _)
  · have swap := ((List.perm_append_comm_assoc t.flatten u v).append_left r.flatten)
    simpa [List.append_assoc] using swap.trans (by
      simpa [List.append_assoc] using hp.append hq :
        (r.flatten ++ (u ++ (t.flatten ++ v))).Perm
          (List.range' a m ++ List.range' (a+m) n))

private theorem emptyInterval (a n w : Nat) : Arr a n 0 w :=
  ⟨[],List.range' a n,rfl,by simp,by simp⟩

private theorem outerRows (a t g w : Nat) (hw : w+1 = 2*a+2*t+g) :
    Arr a (2*t+g) t w := by
  obtain ⟨rs,hl,hs,hp⟩ := complementaryPairs t a g w hw
  exact ⟨rs,List.range' (a+t) g,hl,hs,hp⟩

/-- Merge successive equal-sum rows in pairs. -/
private theorem mergeConsecutive (k v : Nat) (rows : List (List Nat))
    (hl : rows.length = 2*k) (hs : ∀ x ∈ rows, x.sum=v) :
    ∃ rs : List (List Nat), rs.length = k ∧ (∀ x ∈ rs, x.sum=2*v) ∧
      rs.flatten = rows.flatten := by
  induction k generalizing rows with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows; exact ⟨[],rfl,by simp,rfl⟩
  | succ k ih =>
    cases rows with
    | nil => simp at hl
    | cons a tail =>
      cases tail with
      | nil => simp at hl; omega
      | cons b tail =>
        have ht : tail.length = 2*k := by simp at hl; omega
        obtain ⟨rs,hr,hv,hf⟩ := ih tail ht (fun x hx => hs _ (by simp [hx]))
        refine ⟨(a++b)::rs,by simp [hr],?_,by simp [hf,List.append_assoc]⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [List.sum_append,hs a (by simp),hs b (by simp)]; omega
        · exact hv _ hx

private theorem evenTail {r t h v : Nat} (hneed : t < h) (hv : v = r+t+1)
    (lower : Arr 1 r (2*(h-t)-1) v) : Arr 1 (r+2*t+1) h (2*v) := by
  obtain ⟨old,unused,hl,hs,hp⟩ := lower
  obtain ⟨pairs,hpl,hps,hperm⟩ := complementaryPairs t (1+r) 1 (2*v) (by omega)
  have outer : (pairs.flatten ++ [v]).Perm (List.range' (1+r) (2*t+1)) := by
    simpa [show 1+r+t = v by omega] using hperm
  obtain ⟨merged,hm,hms,hflat⟩ := mergeConsecutive (h-t) v ([v] :: old)
    (by simp; omega) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact hs x hx)
  refine ⟨merged++pairs,unused,by simp [hm,hpl]; omega,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (hms _) (hps _)
  · have reorder : ((v :: old.flatten) ++ pairs.flatten ++ unused).Perm
          ((old.flatten ++ unused) ++ (pairs.flatten ++ [v])) := by
      have pq := List.perm_append_comm_assoc pairs.flatten unused []
      apply (List.perm_append_singleton _ _).symm.trans
      simpa [List.append_assoc] using
        (((List.perm_append_comm (l₁ := pairs.flatten) (l₂ := unused)).append_left old.flatten).append_right [v])
    have p := reorder.trans (hp.append outer)
    simpa [hflat,List.append_assoc,Nat.add_assoc] using p
/-- The sufficiency direction of Ando, Gervacio and Kano's Theorem 1.
The leftover labels are exhibited explicitly as a list. -/
theorem disjointConstantSum (n h w : Nat) (hn : 0 < n) (hh : 0 < h)
    (hw : 0 < w) (hmin : 2*h ≤ w+1) (harea : 2*(h*w) ≤ n*(n+1)) :
    ∃ (rows : List (List Nat)) (unused : List Nat), rows.length = h ∧
      (∀ row ∈ rows, row.sum=w) ∧
      (rows.flatten ++ unused).Perm (List.range' 1 n) := by
  change Arr 1 n h w
  induction n using Nat.strongRecOn generalizing h w with
  | ind n ih =>
    by_cases small : w ≤ n+1
    · exact constantSumSmall n h w hh hw hmin harea small
    have hcap : 2*h < n := by
      have hx := Nat.mul_lt_mul_of_pos_left (show n+1 < w by omega) (show 0<2*h by omega)
      apply (Nat.mul_lt_mul_right (show 0<n+1 by omega)).mp
      grind
    by_cases high : 2*n ≤ w
    · let r := n-2*h
      let v := w-(2*r+2*h+1)
      have hn' : n = r+2*h := by dsimp [r]; omega
      have hw' : w = v+(2*r+2*h+1) := by dsimp [v]; omega
      have heq : r*(r+1) + 2*(h*w) = n*(n+1) + 2*(h*v) := by grind
      have sub := ih r (by omega) h v (by omega) hh (by omega) (by omega) (by omega)
      exact hn' ▸ hw' ▸ constantSumExtend r h v sub
    by_cases odd : w%2=1
    · let r := w-n-1
      let t := (2*n-w+1)/2
      have hsplit : n = r+2*t := by dsimp [r,t]; omega
      have hw' : w+1 = 2*(1+r)+2*t+0 := by dsimp [r,t]; omega
      have tail : Arr (1+r) (2*t) t w := by simpa using outerRows (1+r) t 0 w hw'
      by_cases enough : h ≤ t
      · have parts := combineIntervals (emptyInterval 1 r w) (fewerRows tail enough)
        simpa [← hsplit] using parts
      · have heq : r*(r+1)+2*(h*w) = n*(n+1)+2*((h-t)*w) := by
          have hs : h = h-t+t := by omega
          grind
        have head := ih r (by dsimp [r]; omega) (h-t) w (by dsimp [r]; omega)
          (by omega) hw (by omega) (by omega)
        have parts := combineIntervals head tail
        simpa [← hsplit,show h-t+t=h by omega] using parts
    · let v := w/2
      have hw' : w = 2*v := by dsimp [v]; omega
      by_cases broad : 4*h ≤ n
      · have hm : w ≤ 2*(n-1) := by omega
        have hc := Nat.mul_le_mul_left (2*h) hm
        have hd := Nat.mul_le_mul_right (n-1) broad
        have hpos : 0 < n-1 := by omega
        have harea' : 2*(h*w) ≤ (n-1)*((n-1)+1) := by
          have eqn : n-1+1=n := by omega
          grind
        have left := ih (n-1) (by omega) h w hpos hh hw hmin harea'
        have parts := combineIntervals left (emptyInterval (1+(n-1)) 1 w)
        simpa [show n-1+1=n by omega] using parts
      · let r := 2*v-n-1
        let t := n-v
        have hv : v = r+t+1 := by dsimp [r,t]; omega
        have hsplit : n = r+(2*t+1) := by dsimp [r,t]; omega
        have tail := outerRows (1+r) t 1 (2*v) (by omega)
        by_cases enough : h ≤ t
        · have parts := combineIntervals (emptyInterval 1 r (2*v)) (fewerRows tail enough)
          simpa [← hsplit,← hw'] using parts
        · obtain ⟨hr,hrn,hj,hm,ha⟩ := evenResidualBounds n h v (by omega) (by omega)
              (by omega) (by omega) (hw' ▸ harea) (by omega)
          have sub := ih r hrn _ v hr hj (by omega) hm ha
          have parts := evenTail (Nat.lt_of_not_ge enough) hv sub
          simpa [← hw',Nat.add_assoc,← hsplit] using parts
end PackItWide

/-!
Distinct horizontal bars in PackIt!
Co-authors and owners are Cole Dexter and GPT 6.2 Astra.
The board, cell and chronological-turn definitions follow our half-gap formalization.
-/

namespace PackItWide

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


/-- List form of the sufficiency direction of Ando–Gervacio–Kano, Theorem 1
(Discrete Mathematics 82, 1990). The unused list records the complement. -/
def ConstantSumSubsets : Prop := ∀ n h w : Nat,
  0 < n → 0 < h → 0 < w → 2*h ≤ w+1 → 2*(h*w) ≤ n*(n+1) →
  ∃ (rows : List (List Nat)) (unused : List Nat), rows.length=h ∧
    (∀ row ∈ rows, row.sum=w) ∧ (rows.flatten ++ unused).Perm (List.range' 1 n)

/-- Each row is a left-to-right list of bar lengths. The second list orders those
same bars by turn, with a different area at each turn. -/
def DistinctBarGame (w h k : Nat) : Prop :=
  ∃ (rows : List (List Nat)) (lengths : List Nat), rows.length = h ∧
    (∀ row ∈ rows, row.sum = w) ∧ lengths.length = k ∧
    LegalFrom 1 lengths ∧ lengths.Nodup ∧ rows.flatten.Perm lengths

private theorem unitRowAreas (x y : Nat) (row : List Nat) :
    (rowTiles x y 1 1 row).map Rectangle.area = row := by
  induction row generalizing x with
  | nil => rfl
  | cons a rs ih => simp [rowTiles,Rectangle.area,ih]

private theorem unitBoardAreas (y : Nat) (rows : List (List Nat)) :
    (boardTiles y 1 1 rows).map Rectangle.area = rows.flatten := by
  induction rows generalizing y with
  | nil => rfl
  | cons a rs ih => simp [boardTiles,unitRowAreas,ih]

theorem DistinctBarGame.perfect {w h k : Nat} (game : DistinctBarGame w h k) :
    PerfectGame w h k := by
  obtain ⟨rows, lengths, hr, hw, hk, legal, _, hp⟩ := game
  obtain ⟨ms, perm, hmap⟩ := reorder_map Rectangle.area hp (boardTiles 0 1 1 rows) (unitBoardAreas ..)
  refine ⟨ms, by simpa [hk] using congrArg List.length hmap, by rwa [hmap], ?_⟩
  intro u v
  rw [← perm.countP_eq]
  simpa [hr] using board_covers 0 1 1 w rows hw u v

private theorem intervalSum (n : Nat) : (List.range' 1 n).sum = triangular n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range'_1_concat, List.sum_append, ih, triangular]; omega

private theorem sumRows {rows : List (List Nat)} {w : Nat}
    (hw : ∀ row ∈ rows, row.sum = w) : rows.flatten.sum = rows.length*w := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have hr := hw row (by simp)
    have hi := ih (fun r h => hw r (by simp [h]))
    simp [List.sum_append, hr, hi, Nat.add_mul, Nat.add_comm]

private theorem sum_subset {xs ys : List Nat} (hn : xs.Nodup) (hs : xs ⊆ ys) : xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp hn
    have hay := hs (by simp : a ∈ a::xs)
    have hsum := (List.perm_cons_erase hay).sum_nat
    have hsub : xs ⊆ ys.erase a := by
      intro b hb
      apply (List.mem_erase_of_ne (by intro e; subst b; exact ha hb)).mpr
      exact hs (by simp [hb])
    have hi := ih hxs hsub
    simp only [List.sum_cons] at *
    omega

private theorem legal_positive {t : Nat} (ht : 0 < t) {xs : List Nat}
    (h : LegalFrom t xs) : ∀ x ∈ xs, 0 < x := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hhead, htail⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with he | hm
    · omega
    · exact ih (by omega) htail x hm

theorem width_necessary {w h k : Nat} (hw : 0 < w) (game : DistinctBarGame w h k) :
    2*h ≤ w+1 := by
  obtain ⟨rs,ls,hlen,hs,_,hl,hn,hp⟩ := game
  have incl : ls ⊆ List.range' 1 w := by
    intro x hx
    have hxpos := legal_positive (by decide) hl x hx
    obtain ⟨r,hr,hxr⟩ := List.mem_flatten.mp (hp.mem_iff.mpr hx)
    have er := (List.perm_cons_erase hxr).sum_nat
    have sr := hs r hr
    simp only [List.sum_cons] at er
    simp only [List.mem_range'_1]; omega
  have bound := sum_subset hn incl
  have hs' := sumRows hs
  have hp' := hp.sum_nat
  rw [intervalSum] at bound
  apply Nat.le_of_mul_le_mul_left (hc:=hw)
  have hg := twice_triangular w
  grind

private theorem legal_shift_range (start n : Nat) (shift : Nat) (hs : shift ≤ 1) :
    LegalFrom start (List.range' (start+shift) n) := by
  induction n generalizing start with
  | zero => trivial
  | succ n ih =>
    rw [List.range'_succ]
    exact ⟨by omega, by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (start+1)⟩

private theorem legal_append {a : List Nat} {t : Nat} (ha : LegalFrom t a)
    {b : List Nat} (hb : LegalFrom (t+a.length) b) : LegalFrom t (a++b) := by
  induction a generalizing t with
  | nil => simpa using hb
  | cons first a ih =>
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb)⟩

private theorem missing_schedule (before after : Nat) :
    ∃ ls : List Nat, ls.length = before+after ∧ LegalFrom 1 ls ∧ ls.Nodup ∧
      ((before+1)::ls).Perm (List.range' 1 (before+1+after)) := by
  let xs := List.range' 1 before
  let ys := List.range' (before+2) after
  have hcat : xs ++ (before+1)::ys = List.range' 1 (before+1+after) := by
    dsimp [xs,ys]
    have ha : (before+1)::List.range' (before+2) after = List.range' (1+before) (after+1) := by
      rw [List.range'_succ]
      rw [show 1+before=before+1 by omega]
    rw [ha, List.range'_append_1]
    congr 1; omega
  have hperm : ((before+1)::(xs++ys)).Perm (List.range' 1 (before+1+after)) := by
    rw [← hcat]; exact List.perm_middle.symm
  refine ⟨xs++ys, by simp [xs,ys], ?_, (List.nodup_cons.mp (hperm.nodup_iff.mpr (List.nodup_range' ..))).2, hperm⟩
  apply legal_append (by simpa [xs] using legal_shift_range 1 before 0 (by decide))
  simpa [xs,ys,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using legal_shift_range (1+before) after 1 (by decide)


private theorem expansion_propagates {ls : List Nat} {t : Nat}
    (legal : LegalFrom t ls) (distinct : ls.Nodup) (hskip : t ∉ ls) :
    ls = List.range' (t+1) ls.length := by
  induction ls generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have hx : x=t+1 := by
      have choices := legal.1
      have ne : t ≠ x := by intro he; exact hskip (by simp [he])
      omega
    obtain ⟨hx',hxs⟩ := List.nodup_cons.mp distinct
    have ht : t+1 ∉ xs := hx ▸ hx'
    have htail := ih legal.2 hxs ht
    rw [List.length_cons, List.range'_succ]
    exact List.cons.injEq .. |>.mpr ⟨hx,htail⟩

/-- Distinct areas force all expansions to form a suffix of the chronology. -/
theorem distinct_schedule_is_suffix {ls : List Nat} {t : Nat} (hl : LegalFrom t ls)
    (hn : ls.Nodup) :
    ∃ b a : Nat, b+a=ls.length ∧ ls = List.range' t b ++ List.range' (t+b+1) a := by
  induction ls generalizing t with
  | nil => exact ⟨0,0,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hskip,hxs⟩ := List.nodup_cons.mp hn
    rcases hl.1 with hx | hx
    · obtain ⟨b,a,hlen,he⟩ := ih hl.2 hxs
      refine ⟨b+1,a,by simp; omega, ?_⟩
      rw [List.range'_succ]
      simp only [List.cons_append,List.cons.injEq]; refine ⟨hx, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
    · have ht := expansion_propagates hl.2 hxs (hx ▸ hskip)
      refine ⟨0,xs.length+1, by simp, ?_⟩
      simp only [List.range'_zero, List.nil_append, Nat.add_zero, List.range'_succ, List.cons.injEq]
      exact ⟨hx,ht⟩

/-- Exchange the unused numbers for their sum, wherever that number occurs. -/
private theorem exchange (rs : List (List Nat)) (unused : List Nat) (d w : Nat)
    (hd : unused.sum=d) (hpos : ∀ x ∈ unused, 0 < x)
    (hmem : d ∈ rs.flatten ++ unused) (hw : ∀ row ∈ rs, row.sum=w) :
    ∃ newRows : List (List Nat), newRows.length=rs.length ∧
      (∀ row ∈ newRows, row.sum=w) ∧
      (d::newRows.flatten).Perm (rs.flatten ++ unused) := by
  rcases List.mem_append.mp hmem with hin | hin
  · obtain ⟨row,hr,hdrow⟩ := List.mem_flatten.mp hin
    obtain ⟨before,after,hrs⟩ := List.mem_iff_append.mp hr
    obtain ⟨left,right,hrow⟩ := List.mem_iff_append.mp hdrow
    let replacement := left ++ unused ++ right
    have hrep : replacement.sum=w := by
      have hs := hw row hr
      rw [hrow] at hs
      simp only [replacement,List.sum_append,List.sum_cons] at *
      omega
    refine ⟨before ++ replacement::after, by simp [hrs], ?_, ?_⟩
    · intro r h
      rcases List.mem_append.mp h with hb | ht
      · apply hw; simp [hrs,hb]
      · rcases List.mem_cons.mp ht with he | ha
        · simpa [he] using hrep
        · apply hw; simp [hrs,ha]
    · apply List.perm_iff_count.mpr
      intro x
      simp only [hrs, hrow, replacement, List.flatten_append, List.flatten_cons, List.count_append,
        List.count_cons]
      omega
  · have hp := List.perm_cons_erase hin
    have hs := hp.sum_nat
    have hempty : unused.erase d = [] := by
      cases he : unused.erase d with
      | nil => rfl
      | cons x rest =>
        have hx : x ∈ unused := hp.mem_iff.mpr (by simp [he])
        have hp' := hpos x hx
        rw [he] at hs
        simp only [List.sum_cons] at hs
        omega
    have hsingle : unused = [d] := by
      rw [hempty] at hp
      simpa using hp
    exact ⟨rs, rfl, hw, by simpa [hsingle] using
      (List.perm_append_comm (l₁:=[d]) (l₂:=rs.flatten))⟩

/-- The reduction only needs the published disjoint-equal-sums theorem as an input. -/
theorem wide_of_constant_sum_subsets (agk : ConstantSumSubsets) (h w : Nat)
    (hh : 0 < h) (hw : 0 < w) (wide : 2*h ≤ w+1) :
    DistinctBarGame w h (turnCount (h*w)) := by
  let k := turnCount (h*w)
  let n := k+1
  have fit := turnCount_spec (h*w)
  change triangular k ≤ h*w ∧ h*w < triangular n at fit
  let d := triangular n - h*w
  have hd : 0 < d := by omega
  have hdn : d ≤ n := by
    have he : triangular n = triangular k + k + 1 := rfl
    dsimp [d,n] at *; omega
  have area : 2*(h*w) ≤ n*(n+1) := by
    have := twice_triangular n; omega
  obtain ⟨rs,unused,hlen,hs,hperm⟩ := agk n h w (by omega) hh hw wide area
  have hleft : unused.sum=d := by
    have ht := hperm.sum_nat
    rw [List.sum_append, sumRows hs, hlen, intervalSum] at ht
    omega
  have hpos : ∀ x ∈ unused, 0 < x := by
    intro x hx
    have hm := hperm.mem_iff.mp (List.mem_append_right rs.flatten hx)
    simp only [List.mem_range'_1] at hm; omega
  have hmem : d ∈ rs.flatten ++ unused := hperm.mem_iff.mpr (by simp; omega)
  obtain ⟨rows,hr,hsums,hex⟩ := exchange rs unused d w hleft hpos hmem hs
  obtain ⟨ls,hl,legal,hn,hsched⟩ := missing_schedule (d-1) (n-d)
  have hre : d-1+1=d := by omega
  have hs' : d-1+1+(n-d)=n := by omega
  rw [hs',hre] at hsched
  refine ⟨rows,ls, by omega, hsums, by dsimp [k,n] at *; omega, legal, hn, ?_⟩
  exact ((hex.trans hperm).trans hsched.symm).cons_inv

/-- Exactly the boards of width at least 2h−1 admit a perfect game of distinct
horizontal bars. The other boards may still admit games using different shapes. -/
theorem distinct_bar_criterion (h w : Nat) (hh : 0<h) (hw : 0<w) :
    DistinctBarGame w h (turnCount (h*w)) ↔ 2*h ≤ w+1 :=
  ⟨width_necessary hw, wide_of_constant_sum_subsets disjointConstantSum h w hh hw⟩

theorem wide_board_perfect (h w : Nat)
    (hh : 0<h) (hw : 0<w) (wide : 2*h ≤ w+1) : PerfectGame w h (turnCount (h*w)) :=
  (wide_of_constant_sum_subsets disjointConstantSum h w hh hw wide).perfect

/-- Number of eligible shapes with height at most width and width at most M,
summing the number of possible positive heights one width at a time. -/
def shapeCount : Nat → Nat
  | 0 => 0
  | w+1 => shapeCount w + (w+2)/2

private theorem counts_by_parity (q : Nat) :
    shapeCount (2*q) = q*(q+1) ∧ shapeCount (2*q+1) = (q+1)*(q+1) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have even : shapeCount (2*(q+1))=shapeCount (2*q+1) + (q+1) := by
      rw [show 2*(q+1)=2*q+1+1 by omega, shapeCount]
      omega
    have odd : shapeCount (2*(q+1)+1)=shapeCount (2*(q+1))+(q+2) := by
      rw [shapeCount]; omega
    grind

theorem shape_count_formula (M : Nat) : shapeCount M = (M+1)^2/4 := by
  let q := M/2
  have hc := counts_by_parity q
  by_cases even : M=2*q
  · rw [even,hc.1]
    have he : (2*q+1)^2 = 4*(q*(q+1))+1 := by grind
    omega
  · have odd : M=2*q+1 := by omega
    rw [odd,hc.2]
    have he : (2*q+1+1)^2 = 4*((q+1)*(q+1)) := by grind
    omega

theorem three_by_eleven : DistinctBarGame 11 3 7 := by
  refine ⟨[[1,2,8],[4,7],[5,6]],[1,2,4,5,6,7,8],rfl,?_,rfl,?_,by decide,by decide⟩
  · simp
  · simp [LegalFrom]

end PackItWide
namespace PackItWide

private theorem triangular_monotone {a b : Nat} (hab : a ≤ b) :
    triangular a ≤ triangular b := by
  induction b with
  | zero => have := Nat.eq_zero_of_le_zero hab; simp [this]
  | succ b ih =>
    by_cases h : a = b+1
    · simp [h]
    · have := ih (by omega)
      rw [triangular]
      omega

private theorem legal_high_nil {t w : Nat} {ls : List Nat} (gt : w<t) (hl : LegalFrom t ls)
    (fits : ∀ a ∈ ls, a≤w) : ls=[] := by
  cases ls with
  | nil => rfl
  | cons a as =>
    have hh := hl.1
    have ha := fits a (by simp)
    omega

private theorem max_horizontal_sum {w s : Nat} {ls : List Nat} (hs : s<w)
    (hl : LegalFrom (s+1) ls) (fits : ∀ a ∈ ls, a≤w) :
    ls.sum + triangular s + s < triangular w + w := by
  induction ls generalizing s with
  | nil =>
    have h := triangular_monotone (Nat.le_of_lt hs)
    simp only [List.sum_nil, Nat.zero_add]
    omega
  | cons a ls ih =>
    obtain ⟨step, tail⟩ := hl
    have ha := fits a (by simp)
    have rest : ∀ x ∈ ls, x≤w := fun x hx => fits x (by simp [hx])
    by_cases h : s+1<w
    · have bound := ih h tail rest
      rw [triangular] at bound
      simp only [List.sum_cons]
      omega
    · have last : s+1=w := by omega
      have empty := legal_high_nil (by omega : w < s+1+1) tail rest
      subst w
      simp only [empty, List.sum_cons, List.sum_nil, Nat.add_zero, triangular]
      omega

/-- Each chronological length fits the board. On its last possible turn w,
the upper choice w+1 is unavailable, yielding a strict total-area bound. -/
theorem horizontal_capacity {w h : Nat} {ls : List Nat} (hw : 0<w)
    (hl : LegalFrom 1 ls) (hsum : ls.sum=h*w) (fits : ∀ a ∈ ls, a≤w) :
    2*h ≤ w+2 := by
  have capacity := max_horizontal_sum (s:=0) hw hl fits
  simp only [triangular, Nat.add_zero, hsum] at capacity
  have twice := twice_triangular w
  by_cases good : 2*h ≤ w+2
  · exact good
  · have cmp := Nat.mul_le_mul_right w (by omega : w+3 ≤ 2*h)
    grind

end PackItWide

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace PackItWide

private def cellSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => cellSum n f + f n

private theorem cellSum_add (n : Nat) (f g : Nat → Nat) :
    cellSum n (fun i => f i+g i) = cellSum n f + cellSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cellSum,ih]; omega

private theorem cellSum_scale (n c : Nat) (f : Nat → Nat) :
    cellSum n (fun i => f i*c) = cellSum n f*c := by
  induction n with
  | zero => simp [cellSum]
  | succ n ih => simp [cellSum,ih,Nat.add_mul]

private theorem cellSum_interval (n x a : Nat) :
    cellSum n (fun i => if x≤i ∧ i<x+a then 1 else 0) = min n (x+a)-min n x := by
  induction n with
  | zero => simp [cellSum]
  | succ n ih =>
    simp only [cellSum,ih]
    split <;> omega

private theorem interval_weight (n x a c : Nat) (inside : x+a≤n) :
    cellSum n (fun i => if x≤i ∧ i<x+a then c else 0) = a*c := by
  have eqf : (fun i => if x≤i ∧ i<x+a then c else 0) =
      (fun i => (if x≤i ∧ i<x+a then 1 else 0)*c) := by
    funext i
    split <;> simp
  rw [eqf,cellSum_scale,cellSum_interval,Nat.min_eq_right inside,Nat.min_eq_right (show x≤n by omega)]
  simp

private def boardSum (w h : Nat) (f : Nat → Nat → Nat) :=
  cellSum h (fun v => cellSum w (fun u => f u v))

private theorem boardSum_add (w h : Nat) (f g : Nat → Nat → Nat) :
    boardSum w h (fun u v => f u v+g u v) = boardSum w h f + boardSum w h g := by
  simp only [boardSum,cellSum_add]

private theorem area_inside (w h : Nat) (r : Rectangle) (horiz : r.x+r.width≤w)
    (vert : r.y+r.height≤h) :
    boardSum w h (fun u v => if r.contains u v then 1 else 0) = r.area := by
  have row (v : Nat) :
      cellSum w (fun u => if r.contains u v then 1 else 0) =
        if r.y≤v ∧ v<r.y+r.height then r.width else 0 := by
    by_cases hv : r.y≤v ∧ v<r.y+r.height
    · simpa [Rectangle.contains,hv,Nat.mul_one] using interval_weight w r.x r.width 1 horiz
    · simp only [Rectangle.contains,decide_eq_true_eq,if_neg hv]
      have empty : (fun u => if r.x≤u ∧ u<r.x+r.width ∧ r.y≤v ∧ v<r.y+r.height then 1 else 0) =
          (fun _ : Nat => 0) := by funext u; simp [hv]
      rw [empty]
      clear horiz
      induction w with
      | zero => rfl
      | succ w ih => simp [cellSum,ih]
  simpa only [boardSum,row,Rectangle.area,Nat.mul_comm r.width r.height] using
    (interval_weight h r.y r.height r.width vert)

private theorem boardSum_zero (w h : Nat) : boardSum w h (fun _ _ => 0) = 0 := by
  have row (n : Nat) : cellSum n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [cellSum,ih]
  simp [boardSum,row]

private theorem covered_area (w h : Nat) (moves : List Rectangle)
    (inside : ∀ r ∈ moves,r.x+r.width ≤ w ∧ r.y+r.height ≤ h) :
    boardSum w h (fun u v => moves.countP (fun r => r.contains u v)) =
      (moves.map Rectangle.area).sum := by
  induction moves with
  | nil => simpa using boardSum_zero w h
  | cons r rs ih =>
    obtain ⟨hx,hy⟩ := inside r (by simp)
    simp only [List.countP_cons,List.map_cons,List.sum_cons]
    rw [boardSum_add,area_inside w h r hx hy,ih (fun s hs => inside s (by simp [hs])),Nat.add_comm]

/-- Exact coverage puts the upper right cell of every positive-area rectangle
inside the board. Summing the cell counts gives the board area. -/
theorem perfect_geometry {w h : Nat} {moves : List Rectangle}
    (legal : LegalFrom 1 (moves.map Rectangle.area)) (cov : Covers moves ⟨0,0,w,h⟩) :
    (moves.map Rectangle.area).sum = h*w ∧
    ∀ r ∈ moves, r.x+r.width ≤ w ∧ r.y+r.height ≤ h := by
  have inside : ∀ r∈moves, r.x+r.width ≤ w ∧ r.y+r.height ≤ h := by
    intro r hr
    have pos := legal_positive (by decide : 0<1) legal r.area (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have hw : 0<r.width := Nat.pos_of_mul_pos_right pos
    have hh : 0<r.height := Nat.pos_of_mul_pos_left pos
    let u := r.x+r.width-1
    let v := r.y+r.height-1
    have own : r.contains u v = true := by simp [Rectangle.contains,u,v]; omega
    have hit : 0 < moves.countP (fun s => s.contains u v) := List.countP_pos_iff.mpr ⟨r,hr,own⟩
    rw [cov u v] at hit
    split at hit
    next cell =>
      simp only [Rectangle.contains,decide_eq_true_eq,Nat.zero_add] at cell
      dsimp [u,v] at cell
      omega
    next => omega
  refine ⟨?_,inside⟩
  rw [← covered_area w h moves inside]
  have g := congrArg (boardSum w h) (funext (fun u => funext (cov u)))
  rw [g,area_inside w h ⟨0,0,w,h⟩ (by simp) (by simp)]
  exact Nat.mul_comm w h

/-- A legal, cell-exact tiling by horizontal bars has the board's total
area and every chronological bar has length at most the board width. -/
theorem horizontal_geometry {w h : Nat} {moves : List Rectangle}
    (legal : LegalFrom 1 (moves.map Rectangle.area)) (bar : ∀ r ∈ moves, r.height=1)
    (cov : Covers moves ⟨0,0,w,h⟩) :
    (moves.map Rectangle.area).sum = h*w ∧ ∀ a ∈ moves.map Rectangle.area, a≤w := by
  obtain ⟨total,inside⟩ := perfect_geometry legal cov
  refine ⟨total,?_⟩
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  have bound := (inside r hr).1
  simp only [Rectangle.area,bar r hr,Nat.mul_one]
  omega

end PackItWide

namespace PackItWide

/-- A chronological list of rectangles fills every board cell exactly once, and
each move is a horizontal bar of height one. Lengths may repeat. -/
def HorizontalPerfectGame (w h k : Nat) : Prop :=
  ∃ moves : List Rectangle, moves.length = k ∧ LegalFrom 1 (moves.map Rectangle.area) ∧
    (∀ r ∈ moves, r.height=1) ∧ Covers moves ⟨0,0,w,h⟩

theorem HorizontalPerfectGame.perfect {w h k : Nat} (g : HorizontalPerfectGame w h k) :
    PerfectGame w h k := by
  obtain ⟨ms,hlen,hleg,_,hcov⟩ := g
  exact ⟨ms,hlen,hleg,hcov⟩

private theorem unitRowHeights (x y : Nat) (row : List Nat) :
    ∀ r ∈ rowTiles x y 1 1 row, r.height=1 := by
  induction row generalizing x with
  | nil => simp [rowTiles]
  | cons a xs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · exact ih _ _ hr

private theorem unitBoardHeights (y : Nat) (rows : List (List Nat)) :
    ∀ r ∈ boardTiles y 1 1 rows, r.height=1 := by
  induction rows generalizing y with
  | nil => simp [boardTiles]
  | cons row rows ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact unitRowHeights 0 y row r hr
    · exact ih (y+1) r hr

theorem DistinctBarGame.horizontal {w h k : Nat} (game : DistinctBarGame w h k) :
    HorizontalPerfectGame w h k := by
  obtain ⟨rows,ls,hr,hw,hk,legal,_,hp⟩ := game
  obtain ⟨ms,perm,hmap⟩ := reorder_map Rectangle.area hp (boardTiles 0 1 1 rows) (unitBoardAreas ..)
  refine ⟨ms, by simpa [hk] using congrArg List.length hmap, by rwa [hmap],
    fun r hm => unitBoardHeights 0 rows r (perm.mem_iff.mpr hm), ?_⟩
  intro u v
  rw [← perm.countP_eq]
  simpa [hr] using board_covers 0 1 1 w rows hw u v

private theorem determineTurnCount (area j : Nat)
    (lo : triangular j ≤ area) (hi : area < triangular (j+1)) :
    turnCount area = j := by
  obtain ⟨h₁,h₂⟩ := turnCount_spec area
  by_cases h : turnCount area < j
  · have hc : triangular (turnCount area+1) ≤ triangular j := triangular_monotone (by omega)
    omega
  · by_cases g : j<turnCount area
    · have hc : triangular (j+1) ≤ triangular (turnCount area) := triangular_monotone (by omega)
      omega
    · omega

/-- At width 2h−2, the first h−1 rows take w−1 turns. The last turn
places a single full-width row. -/
theorem boundary_horizontal (q : Nat) :
    HorizontalPerfectGame (2*q+2) (q+2) (turnCount ((q+2)*(2*q+2))) := by
  let w := 2*q+2
  have hw : 0<w := by dsimp [w]; omega
  have small : turnCount ((q+1)*w) = 2*q+1 := by
    apply determineTurnCount
    · have h := twice_triangular (2*q+1)
      dsimp [w]; grind
    · have h := twice_triangular (2*q+1+1)
      dsimp [w]; grind
  have full : turnCount ((q+2)*w) = w := by
    apply determineTurnCount
    · have h := twice_triangular w
      dsimp [w] at *; grind
    · have h := twice_triangular (w+1)
      dsimp [w] at *; grind
  change HorizontalPerfectGame w (q+2) (turnCount ((q+2)*w))
  rw [full]
  have early := ((distinct_bar_criterion (q+1) w (by omega) hw).mpr (by dsimp [w]; omega)).horizontal
  rw [small] at early
  obtain ⟨ms,hlen,hleg,hbars,hcov⟩ := early
  let last : Rectangle := ⟨0,q+1,w,1⟩
  refine ⟨ms++[last], by simp [hlen,w], ?_, ?_, ?_⟩
  · rw [List.map_append]
    apply legal_append hleg
    have ht : 1+(ms.map Rectangle.area).length = w := by simp [hlen,w]; omega
    change (last.area = 1+(ms.map Rectangle.area).length ∨ _) ∧ True
    exact ⟨Or.inl (by simpa [last,Rectangle.area] using ht.symm),trivial⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hbars r hr
    · simpa [last] using congrArg Rectangle.height (List.mem_singleton.mp hr)
  · intro u v
    rw [List.countP_append, hcov u v]
    simp [last,Rectangle.contains]
    split <;> split <;> split <;> omega

end PackItWide

namespace PackItWide

/-- A perfect game with height-one rectangles exists exactly when the width is
at least 2h−2. The necessity applies to every chronological geometric witness. -/
theorem horizontal_bar_criterion (h w : Nat) (hh : 0<h) (hw : 0<w) :
    HorizontalPerfectGame w h (turnCount (h*w)) ↔ 2*h ≤ w+2 := by
  constructor
  · rintro ⟨moves,_,legal,bars,covers⟩
    obtain ⟨area,fits⟩ := horizontal_geometry legal bars covers
    exact horizontal_capacity hw legal area fits
  · intro wide
    by_cases distinct : 2*h ≤ w+1
    · exact ((distinct_bar_criterion h w hh hw).mpr distinct).horizontal
    · let q := h-2
      have he : h=q+2 := by dsimp [q]; omega
      have we : w=2*q+2 := by dsimp [q]; omega
      simpa only [he,we] using boundary_horizontal q

/-- The sharp horizontal classification implies unrestricted existence
throughout this width range. -/
theorem horizontal_board_perfect (h w : Nat) (hh : 0<h) (hw : 0<w) (hfit : 2*h ≤ w+2) :
    PerfectGame w h (turnCount (h*w)) :=
  ((horizontal_bar_criterion h w hh hw).mpr hfit).perfect

/-- Number of rectangular shapes of width at most M supporting a horizontal
perfect game after choosing the longer side as the width. -/
def horizontalShapeCount : Nat → Nat
  | 0 => 0
  | w+1 => horizontalShapeCount w + (w+3)/2

theorem horizontal_shape_count (M : Nat) :
    horizontalShapeCount M = (M+1)^2/4 + M/2 := by
  have hw (n : Nat) : horizontalShapeCount n = shapeCount n+n/2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [horizontalShapeCount,shapeCount,ih]
      omega
  rw [hw,shape_count_formula]

end PackItWide
namespace PackItWide

/-- Put horizontal bar rows below a two-row strip containing two rectangles. -/
theorem mixed_row_covers (rows : List (List Nat)) (w a b : Nat)
    (sum : ∀ row ∈ rows, row.sum=w) (ab : a+b=w) :
    Covers (boardTiles 0 1 1 rows ++
      [⟨0,rows.length,a,2⟩, ⟨a,rows.length,b,2⟩]) ⟨0,0,w,rows.length+2⟩ := by
  intro u v
  have cover := board_covers 0 1 1 w rows sum u v
  simp only [Nat.mul_one] at cover
  rw [List.countP_append,cover]
  simp only [List.countP_cons,List.countP_nil,Rectangle.contains,Nat.zero_add,decide_eq_true_eq]
  repeat' split
  all_goals omega

theorem mixedStripGame (w a b : Nat) (rows : List (List Nat)) (areas : List Nat)
    (sum : ∀ row ∈ rows, row.sum=w) (ab : a+b=w)
    (order : (rows.flatten ++ [2*a,2*b]).Perm areas) (legal : LegalFrom 1 areas) :
    PerfectGame w (rows.length+2) areas.length := by
  let tiles := boardTiles 0 1 1 rows ++
    [⟨0,rows.length,a,2⟩,⟨a,rows.length,b,2⟩]
  have tileAreas : tiles.map Rectangle.area = rows.flatten ++ [2*a,2*b] := by
    simp [tiles,unitBoardAreas,Rectangle.area,Nat.mul_comm]
  obtain ⟨moves,perm,ordered⟩ := reorder_map Rectangle.area order tiles tileAreas
  refine ⟨moves,by simpa using congrArg List.length ordered, by rwa [ordered],?_⟩
  intro u v
  rw [← perm.countP_eq]
  exact mixed_row_covers rows w a b sum ab u v

/-- Both odd boundary lines use the same two-row strip. The Boolean inserts
an additional full horizontal row after the first copy of the width. -/
theorem odd_strip_perfect (a : Nat) (extra : Bool) :
    PerfectGame (2*a+3) (a+3+extra.toNat) (2*a+3+extra.toNat) := by
  let w := 2*a+3
  obtain ⟨pairs,hlen,hsum,hperm⟩ := complementaryPairs a 2 0 w (by dsimp [w]; omega)
  have order : pairs.flatten.Perm (List.range' 2 (2*a)) := by simpa using hperm
  let singles : List (List Nat) := if extra then [[w],[w]] else [[w]]
  let rows := pairs ++ singles
  let low := 2*(a+1)
  let high := 2*(a+2)
  let areas := List.range' 2 (2*a) ++ low :: (singles.flatten ++ [high])
  have sums : ∀ row ∈ rows,row.sum=w := by
    intro row hr
    rcases List.mem_append.mp hr with hp|hs
    · exact hsum row hp
    · cases extra <;> simp [singles] at hs <;> simp [hs]
  have appendix : (singles.flatten ++ [low,high]).Perm (low::(singles.flatten ++ [high])) :=
    List.perm_middle
  have schedule : (rows.flatten ++ [low,high]).Perm areas := by
    simpa only [rows,List.flatten_append,List.append_assoc,areas] using order.append appendix
  have legal : LegalFrom 1 areas := by
    apply legal_append (a:=List.range' 2 (2*a)) (legal_shift_range 1 (2*a) 1 (by decide))
    cases extra <;> simp [singles,LegalFrom,low,high,w] <;> omega
  have game := mixedStripGame w (a+1) (a+2) rows areas sums (by dsimp [w];omega) schedule legal
  have height : rows.length+2 = a+3+extra.toNat := by
    cases extra <;> simp [rows,singles,hlen] <;> omega
  have turns : areas.length = 2*a+3+extra.toNat := by
    cases extra <;> simp [areas,singles] <;> omega
  rwa [height,turns] at game

theorem one_by_two_domino : PerfectGame 1 2 1 := by
  let r : Rectangle := ⟨0,0,1,2⟩
  refine ⟨[r],rfl,by simp [r,LegalFrom,Rectangle.area],?_⟩
  intro u v
  simp [r,Rectangle.contains]

theorem one_by_three_bars : PerfectGame 1 3 2 := by
  let r : Rectangle := ⟨0,0,1,1⟩
  let s : Rectangle := ⟨0,1,1,2⟩
  refine ⟨[r,s],rfl,by simp [r,s,LegalFrom,Rectangle.area],?_⟩
  intro u v
  simp only [List.countP_cons,List.countP_nil,Rectangle.contains,r,s,Nat.zero_add,decide_eq_true_eq]
  repeat' split
  all_goals omega

end PackItWide
namespace PackItWide

theorem odd_strip_at_turnCount (a : Nat) (extra : Bool) :
    PerfectGame (2*a+3) (a+3+extra.toNat)
      (turnCount ((a+3+extra.toNat)*(2*a+3))) := by
  have exactTurns : turnCount ((a+3+extra.toNat)*(2*a+3)) = 2*a+3+extra.toNat := by
    apply determineTurnCount
    · have form := twice_triangular (2*a+3+extra.toNat)
      cases extra <;> simp only [Bool.toNat_false, Bool.toNat_true] at * <;> grind
    · have form := twice_triangular (2*a+3+extra.toNat+1)
      cases extra <;> simp only [Bool.toNat_false, Bool.toNat_true] at * <;> grind
  rw [exactTurns]
  exact odd_strip_perfect a extra

theorem odd_three_strip (a : Nat) : PerfectGame (2*a+3) (a+3)
    (turnCount ((a+3)*(2*a+3))) := odd_strip_at_turnCount a false

theorem odd_five_strip (a : Nat) : PerfectGame (2*a+3) (a+4)
    (turnCount ((a+4)*(2*a+3))) := odd_strip_at_turnCount a true

end PackItWide
namespace PackItWide

/-- At width 2h−4 a two-row strip supplies the two exceptional areas, and
one-row bars fill the remaining rows. -/
theorem even_strip_perfect (q : Nat) : PerfectGame (2*q+4) (q+4) (2*q+5) := by
  let w := 2*q+4
  let lo := List.range' 1 (q+1)
  let mid := List.range' (q+3) q
  let rowsWidth := 2*q+3
  let duplicate := 2*q+2
  let miss := q+2
  obtain ⟨rows,hlen,sums,perm⟩ := complementaryPairs (q+1) 1 1 w (by dsimp [w]; omega)
  have cat : lo ++ (miss :: (mid ++ [rowsWidth])) = List.range' 1 (2*(q+1)+1) := by
    have hm : mid ++ [rowsWidth] = List.range' (q+3) (q+1) := by
      rw [List.range'_concat]
      simp [mid,rowsWidth,Nat.add_comm,Nat.mul_comm]
      omega
    rw [hm]
    have hu : miss :: List.range' (q+3) (q+1) = List.range' (1+(q+1)) (q+2) := by
      rw [List.range'_succ]
      rw [show 1+(q+1)=q+2 by omega]; rfl
    rw [hu]
    dsimp [lo]
    rw [List.range'_append_1]
    congr 1 <;> omega
  have rp : rows.flatten.Perm (lo ++ (mid ++ [rowsWidth])) := by
    have z := (List.perm_append_singleton miss rows.flatten).symm
    have hp : (rows.flatten ++ [miss]).Perm (List.range' 1 (2*(q+1)+1)) := by
      simpa [miss,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using perm
    exact (z.trans (hp.trans (cat ▸ List.perm_middle))).cons_inv
  let areas := lo ++ (mid ++ [duplicate,rowsWidth,w,w+2])
  let rs := rows++[[w]]
  have hs : ∀ row ∈ rs, row.sum=w := by
    intro row hr
    rcases List.mem_append.mp hr with hr | hr
    · exact sums row hr
    · simp only [List.mem_singleton] at hr
      simp [hr]
  have order : (rs.flatten ++ [2*(q+1),2*(q+3)]).Perm areas := by
    have shuffle : [rowsWidth,w,duplicate,w+2].Perm [duplicate,rowsWidth,w,w+2] :=
      List.perm_middle (l₁:=[rowsWidth,w]) (l₂:=[w+2])
    have p := (rp.append_right [w,duplicate,w+2]).trans (by
      simpa [List.append_assoc] using (shuffle.append_left mid).append_left lo)
    simpa [rs,areas,duplicate,w,List.append_assoc,show 2*(q+1)=2*q+2 by omega,
      show 2*(q+3)=2*q+4+2 by omega] using p
  have legal : LegalFrom 1 areas := by
    apply legal_append (a:=lo) (by simpa [lo] using legal_shift_range 1 (q+1) 0 (by decide))
    apply legal_append (a:=mid)
    · have time : 1+lo.length = q+2 := by simp [lo]; omega
      rw [time]
      exact legal_shift_range (q+2) q 1 (by decide)
    · simp [lo,mid,duplicate,rowsWidth,w,LegalFrom]
      omega
  have g := mixedStripGame w (q+1) (q+3) rs areas hs (by dsimp [w]; omega) order legal
  simpa [rs,areas,lo,mid,w,hlen,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
    Nat.two_mul] using g

theorem two_by_three_bars : PerfectGame 2 3 3 := by
  let moves : List Rectangle := [⟨0,0,1,1⟩,⟨0,1,1,2⟩,⟨1,0,1,3⟩]
  refine ⟨moves,rfl,by simp [moves,LegalFrom,Rectangle.area],?_⟩
  intro u v
  simp only [moves,List.countP_cons,List.countP_nil,Rectangle.contains,
    Nat.zero_add,Nat.reduceAdd,decide_eq_true_eq]
  repeat' split
  all_goals omega

end PackItWide
namespace PackItWide

theorem even_strip_canonical (a : Nat) :
    PerfectGame (2*a+4) (a+4) (turnCount ((a+4)*(2*a+4))) := by
  have t : turnCount ((a+4)*(2*a+4)) = 2*a+5 := by
    apply determineTurnCount
    · have h := twice_triangular (2*a+5)
      grind
    · have h := twice_triangular (2*a+5+1)
      grind
  rw [t]
  exact even_strip_perfect a

/-- The three mixed-rectangle strip families together with horizontal bars
cover every positive board of width at least 2h−5. -/
theorem additive_five_perfect (h w : Nat) (hh : 0<h) (hw : 0<w) (fit : 2*h ≤ w+5) :
    PerfectGame w h (turnCount (h*w)) := by
  by_cases horizontal : 2*h ≤ w+2
  · exact horizontal_board_perfect h w hh hw horizontal
  by_cases narrow₃ : 2*h = w+3
  · by_cases small : h<3
    · have he : h=2 := by omega
      have we : w=1 := by omega
      subst h; subst w; exact one_by_two_domino
    · let a := h-3
      have he : h=a+3 := by dsimp [a]; omega
      have we : w=2*a+3 := by dsimp [a]; omega
      rw [he,we]; exact odd_three_strip a
  by_cases narrow₄ : 2*h = w+4
  · by_cases small : h<4
    · have he : h=3 := by omega
      have we : w=2 := by omega
      subst h; subst w; exact two_by_three_bars
    · let a := h-4
      have he : h=a+4 := by dsimp [a]; omega
      have we : w=2*a+4 := by dsimp [a]; omega
      rw [he,we]; exact even_strip_canonical a
  · by_cases small : h<4
    · have he : h=3 := by omega
      have we : w=1 := by omega
      subst h; subst w; exact one_by_three_bars
    · let a := h-4
      have he : h=a+4 := by dsimp [a]; omega
      have we : w=2*a+3 := by dsimp [a]; omega
      rw [he,we]; exact odd_five_strip a

end PackItWide

namespace PackItWide

private theorem legal_minimum {t : Nat} {xs : List Nat} (legal : LegalFrom t xs) :
    (List.range' t xs.length).sum ≤ xs.sum ∧
    (xs.sum = (List.range' t xs.length).sum → xs = List.range' t xs.length) := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := legal
    obtain ⟨bound,forced⟩ := ih tail
    simp only [List.length_cons,List.range'_succ,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro eq
    have first : a=t := by omega
    have rest : xs.sum = (List.range' (t+1) xs.length).sum := by omega
    subst a
    exact congrArg (List.cons t) (forced rest)

/-- On a triangular-area board turn m must have area exactly m. Every m up
to the turn count therefore factors into two side lengths that fit the board. -/
theorem triangular_game_requires_factors {w h k : Nat} (total : h*w=triangular k)
    (game : PerfectGame w h k) (m : Nat) (hm : 1≤m) (hk : m≤k) :
    ∃ a b : Nat, a≤w ∧ b≤h ∧ a*b=m := by
  obtain ⟨moves, n, legal, cov⟩ := game
  obtain ⟨board,inside⟩ := perfect_geometry legal cov
  have length : (moves.map Rectangle.area).length = k := by simpa using n
  have schedule : moves.map Rectangle.area = List.range' 1 k := by
    have eq := (legal_minimum legal).2
    rw [length,intervalSum] at eq
    exact eq (board.trans total)
  have used : m ∈ moves.map Rectangle.area := by
    rw [schedule,List.mem_range'_1]
    omega
  obtain ⟨r,hr,area⟩ := List.mem_map.mp used
  have ⟨a,b⟩ := inside r hr
  exact ⟨r.width,r.height,by omega,by omega,area⟩

/-- Formalization of the 6 by 6 example of Garrison, Heule and Subercaseaux
(FUN 2024, p. 14:5). The board forces a seventh turn of area seven, whose rectangular
factorizations both have one side longer than the board. -/
theorem no_perfect_six_by_six : ¬PerfectGame 6 6 (turnCount 36) := by
  have turns : turnCount 36 = 8 := determineTurnCount 36 8 (by decide) (by decide)
  rw [turns]
  intro game
  obtain ⟨a,b,ha,hb,hab⟩ :=
    triangular_game_requires_factors (by decide : 6*6=triangular 8) game 7 (by decide) (by decide)
  have no_factor : ∀ i j : Fin 7, i.val*j.val ≠ 7 := by decide
  exact no_factor ⟨a,by omega⟩ ⟨b,by omega⟩ hab

end PackItWide

namespace PackItWide

/-- Five is the greatest additive slack in a guarantee with slope two.
The counterexample for every larger slack is the same 6-by-6 board. -/
theorem optimal_additive_guarantee (c : Nat) :
    (∀ h w : Nat, 0<h → 0<w → 2*h ≤ w+c → PerfectGame w h (turnCount (h*w))) ↔ c≤5 := by
  constructor
  · intro guarantee
    by_cases small : c≤5
    · exact small
    · exact False.elim (no_perfect_six_by_six (guarantee 6 6 (by decide) (by decide) (by omega)))
  · intro small h w hh hw fit
    exact additive_five_perfect h w hh hw (by omega)

end PackItWide
namespace PackItWide

/-- Exchange row and column coordinates, preserving the played area at every turn. -/
def Rectangle.transposed (r : Rectangle) : Rectangle := ⟨r.y,r.x,r.height,r.width⟩

theorem PerfectGame.transpose {w h k : Nat} (game : PerfectGame w h k) : PerfectGame h w k := by
  obtain ⟨moves,len,legal,cover⟩ := game
  refine ⟨moves.map Rectangle.transposed,by simpa using len,?_,?_⟩
  · have same : Rectangle.area ∘ Rectangle.transposed = Rectangle.area := by
      funext r
      exact Nat.mul_comm _ _
    rwa [List.map_map,same]
  · intro u v
    have flip (r : Rectangle) : r.transposed.contains u v = r.contains v u := by
      simp [Rectangle.transposed,Rectangle.contains,and_left_comm,and_assoc,and_comm]
    rw [List.countP_map]
    change moves.countP (fun r => r.transposed.contains u v) = _
    simp only [flip]
    simpa only [Rectangle.contains,and_assoc,and_left_comm,and_comm] using cover v u

private theorem doubleRowAreas (x y : Nat) (row : List Nat) :
    (rowTiles x y 1 2 row).map Rectangle.area = row.map (fun i => 2*i) := by
  induction row generalizing x with
  | nil => rfl
  | cons a as ih => simp [rowTiles,Rectangle.area,ih,Nat.mul_comm]

private theorem doubleStripGame (w : Nat) (rows : List (List Nat)) (u v areas : List Nat)
    (sums : ∀ row ∈ rows,row.sum=w) (hu : u.sum=w) (hv : v.sum=w)
    (order : (rows.flatten ++ u.map (fun i => 2*i) ++ v.map (fun i => 2*i)).Perm areas)
    (legal : LegalFrom 1 areas) : PerfectGame w (rows.length+4) areas.length := by
  let tiles := boardTiles 0 1 1 rows ++ rowTiles 0 rows.length 1 2 u ++
    rowTiles 0 (rows.length+2) 1 2 v
  have area := show tiles.map Rectangle.area =
      rows.flatten ++ u.map (fun i => 2*i) ++ v.map (fun i => 2*i) by
    simp [tiles,unitBoardAreas,doubleRowAreas]
  obtain ⟨moves,perm,ordered⟩ := reorder_map Rectangle.area order tiles area
  refine ⟨moves,by simpa using congrArg List.length ordered,by rwa [ordered],?_⟩
  intro x y
  rw [← perm.countP_eq]
  dsimp only [tiles]
  rw [List.countP_append,List.countP_append,board_covers 0 1 1 w rows sums x y,
    row_covers 0 rows.length 1 2 u x y, row_covers 0 (rows.length+2) 1 2 v x y,hu,hv]
  simp only [Nat.mul_one,Rectangle.contains,Nat.zero_add,decide_eq_true_eq]
  repeat' split
  all_goals omega

theorem six_gap_large (a : Nat) :
    PerfectGame (2*a+8) (a+7) (turnCount ((a+7)*(2*a+8))) := by
  let w := 2*a+8
  let q := a+4
  obtain ⟨pairs,hlen,hs,hp⟩ := complementaryPairs (a+1) 3 1 w (by dsimp [w]; omega)
  have source : (pairs.flatten ++ [q]).Perm (List.range' 3 (2*a+3)) := by
    rw [show 2*(a+1)+1=2*a+3 by omega] at hp
    simpa [q,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp
  let rows := pairs ++ [[1,w-1],[w]]
  let u := [q+1,q-1]
  let v := [q+1,1,q-2]
  let pre := List.range' 1 (a+3)
  let expanded := List.range' (a+5) a
  let late := List.range' (2*a+4) 5
  let areas := pre ++ (expanded ++ (late ++ [w+2,w+2]))
  have sums : ∀ row ∈ rows, row.sum=w := by
    intro row hr
    rcases List.mem_append.mp hr with hr|hr
    · exact hs row hr
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [w] <;> omega
  have sumU : u.sum=w := by simp [u,q,w]; omega
  have sumV : v.sum=w := by simp [v,q,w]; omega
  have order : (rows.flatten ++ u.map (fun i => 2*i) ++ v.map (fun i => 2*i)).Perm areas := by
    apply List.perm_iff_count.mpr
    intro z
    have base := List.perm_iff_count.mp source z
    simp only [rows,v,u,areas,pre,expanded,late,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.cons_append,List.nil_append,List.map_cons,
      List.map_nil,List.count_append,List.count_cons,List.count_nil,List.count_range_1',
      beq_iff_eq,Nat.zero_add,q,w] at base ⊢
    repeat' first | omega | split at base | split
    all_goals omega
  have legal : LegalFrom 1 areas := by
    apply legal_append (a:=pre) (by simpa [pre] using legal_shift_range 1 (a+3) 0 (by decide))
    have next : 1+pre.length=a+4 := by simp [pre]; omega
    rw [next]
    apply legal_append (a:=expanded) (legal_shift_range (a+4) a 1 (by decide))
    have next : a+4+expanded.length=2*a+4 := by simp [expanded]; omega
    rw [next]
    apply legal_append (a:=late) (by simpa [late] using legal_shift_range (2*a+4) 5 0 (by decide))
    simp [late,w,LegalFrom]
  have game := doubleStripGame w rows u v areas sums sumU sumV order legal
  have height : rows.length+4=a+7 := by simp [rows,hlen]
  have turns : areas.length=2*a+10 := by simp [areas,pre,expanded,late];omega
  have canonical : turnCount ((a+7)*(2*a+8))=2*a+10 := by
    apply determineTurnCount
    · have := twice_triangular (2*a+10); grind
    · have := twice_triangular (2*a+10+1); grind
  rwa [canonical,← height,← turns]

/-- On the entire next positive-width boundary the 6 by 6 board is the
unique exception to perfect play. -/
theorem six_gap_iff {w h : Nat} (hw : 0<w) (line : 2*h = w+6) :
    PerfectGame w h (turnCount (h*w)) ↔ w ≠ 6 := by
  constructor
  · intro game six
    have he : h=6 := by omega
    subst w
    subst h
    exact no_perfect_six_by_six game
  · intro allowed
    by_cases small : w<8
    · have cases : (h=4 ∧ w=2) ∨ (h=5 ∧ w=4) := by omega
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (additive_five_perfect 2 4 (by decide) (by decide) (by decide)).transpose
      · exact (additive_five_perfect 4 5 (by decide) (by decide) (by decide)).transpose
    · let a := h-7
      have we : w=2*a+8 := by dsimp [a]; omega
      have he : h=a+7 := by dsimp [a]; omega
      rw [we,he]
      exact six_gap_large a

end PackItWide

namespace PackItWide

/-- The entire region between and above width 2h−6 is classified. -/
theorem six_region_criterion {h w : Nat} (hh : 0<h) (hw : 0<w) (region : 2*h≤w+6) :
    PerfectGame w h (turnCount (h*w)) ↔ ¬(h=6 ∧ w=6) := by
  constructor
  · rintro game ⟨rfl,rfl⟩
    exact no_perfect_six_by_six game
  · intro allows
    by_cases previous : 2*h≤w+5
    · exact additive_five_perfect h w hh hw previous
    · have line : 2*h = w+6 := by omega
      exact (six_gap_iff hw line).mpr (fun eq => allows ⟨by omega,eq⟩)

end PackItWide

namespace PackItWide

private theorem doubleBoardAreas (y : Nat) (bands : List (List Nat)) :
    (boardTiles y 1 2 bands).map Rectangle.area = bands.flatten.map (fun i => 2*i) := by
  induction bands generalizing y with
  | nil => rfl
  | cons b rest ih => simp [boardTiles,doubleRowAreas,ih]

/-- A list of unit-height rows followed by a list of height-two bands can be
played in any legal chronological ordering of their combined areas. -/
theorem bandsGame (w : Nat) (rows bands : List (List Nat)) (areas : List Nat)
    (rsum : ∀ x ∈ rows, x.sum=w) (bsum : ∀ x ∈ bands, x.sum=w)
    (perm : (rows.flatten ++ bands.flatten.map (fun i => 2*i)).Perm areas)
    (leg : LegalFrom 1 areas) :
    PerfectGame w (rows.length+2*bands.length) areas.length := by
  let tiles := boardTiles 0 1 1 rows ++ boardTiles rows.length 1 2 bands
  have hs : tiles.map Rectangle.area = rows.flatten ++ bands.flatten.map (fun i => 2*i) := by
    simp [tiles,unitBoardAreas,doubleBoardAreas]
  obtain ⟨moves,pm,ha⟩ := reorder_map Rectangle.area perm tiles hs
  refine ⟨moves,by simpa using congrArg List.length ha,by rwa [ha],?_⟩
  intro x y
  rw [← pm.countP_eq]
  change (boardTiles 0 1 1 rows ++ boardTiles rows.length 1 2 bands).countP _ = _
  rw [List.countP_append,board_covers 0 1 1 w rows rsum x y,
    board_covers rows.length 1 2 w bands bsum x y]
  simp only [Rectangle.contains,Nat.mul_one,Nat.zero_add,decide_eq_true_eq]
  repeat' split
  all_goals omega

end PackItWide
namespace PackItWide

/-- Half the excess over the width at the j-th extra turn (j starts at one). -/
def stripStep (j : Nat) : Nat := (j+1)/2

/-- Partial sums of half-excesses, in units of width in a two-row strip. -/
def stripTotal : Nat → Nat
  | 0 => 0
  | j+1 => stripTotal j + stripStep (j+1)

/-- The complete list of positive area increments up to the given index. -/
def stripLabels (r : Nat) : List Nat := (List.range' 1 r).map fun j => 2*stripTotal j

/-- The chronology of the final r moves. -/
def stripTail (w r : Nat) : List Nat :=
  (List.range' 1 r).map fun j => w+2*stripStep j

end PackItWide
namespace PackItWide

private theorem strip_step_pos (j : Nat) : 0 < stripStep (j+1) := by
  dsimp [stripStep]
  omega

private theorem strip_increases {i j : Nat} (h : i<j) : stripTotal i < stripTotal j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have pos := strip_step_pos j
    rw [stripTotal]
    by_cases eq : i=j
    · subst i; omega
    · have small := ih (by omega)
      omega

private theorem strip_label_nodup (r : Nat) : (stripLabels r).Nodup := by
  change ((List.range' 1 r).map (fun i => 2*stripTotal i)).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  apply (List.pairwise_lt_range' (s:=1) (n:=r)).imp
  intro i j h
  have := strip_increases h
  omega

private theorem strip_label_bounds {q r : Nat} (bound : 2*stripTotal (r+1) ≤ q) :
    ∀ z ∈ stripLabels r, 0 < z ∧ z < q := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  have b := List.mem_range'_1.mp hj
  have pos := strip_increases (by omega : 0 < j)
  have high := strip_increases (by omega : j < r+1)
  exact ⟨by omega,by omega⟩

private theorem strip_labels_next (r : Nat) :
    stripLabels (r+1) = stripLabels r ++ [2*stripTotal (r+1)] := by
  simp [stripLabels,List.range'_concat,Nat.add_comm]

private theorem strip_tail_next (w r : Nat) :
    stripTail w (r+1) = stripTail w r ++ [w+2*stripStep (r+1)] := by
  simp [stripTail,List.range'_concat,Nat.add_comm]

/-- Each two-row strip contributes a final-turn tile and compensating tiles.
The internal partial sums occur on both sides of complementary area pairs. -/
private theorem strip_band_data_general (q p r : Nat) (bound : 2*stripTotal (r+1) ≤ p) :
    ∃ bands : List (List Nat), bands.length = r+1 ∧ (∀ b ∈ bands,b.sum=q+p) ∧
      ∀ z, (((bands.flatten).map (fun i => 2*i)).count z) =
        (stripTail (2*q) (r+1)).count z + (stripLabels r).count z +
        ((stripLabels r).map (fun i => 2*p-i)).count z +
        (if 2*p-2*stripTotal (r+1)=z then 1 else 0) := by
  induction r with
  | zero =>
    refine ⟨[[q+1,p-1]],rfl,?_,?_⟩
    · intro b hb
      simp only [List.mem_singleton] at hb
      have hp : 2≤p := by simpa [stripTotal,stripStep] using bound
      simp [hb]
      omega
    · intro z
      have mul : 2*(p-1) = 2*p-2 := by omega
      have top : 2*(q+1) = 2*q+2 := by omega
      simp [stripTail,stripLabels,stripTotal,stripStep,List.count_cons,beq_iff_eq,mul,top,
        Nat.add_comm]
  | succ r ih =>
    have increasing := strip_increases (by omega : r+1 < r+1+1)
    obtain ⟨bands,hlen,hsums,counts⟩ := ih (by omega)
    let newBand := [q+stripStep (r+1+1),stripTotal (r+1),p-stripTotal (r+1+1)]
    have total : stripTotal (r+1+1) = stripTotal (r+1) + stripStep (r+1+1) := rfl
    have high : 2*(q+stripStep (r+1+1)) = 2*q + 2*stripStep (r+1+1) := by omega
    have low : 2*(p-stripTotal (r+1+1)) = 2*p-2*stripTotal (r+1+1) := by omega
    refine ⟨bands++[newBand],by simp [hlen], ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb|hb
      · exact hsums b hb
      · rw [List.mem_singleton.mp hb]
        simp [newBand]; omega
    · intro z
      rw [strip_tail_next (2*q) (r+1),strip_labels_next]
      simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
        List.map_append,List.map_cons,List.map_nil,List.count_append,List.count_cons,
        List.count_nil,Nat.zero_add,beq_iff_eq,newBand,high,low,counts]
      omega

private theorem strip_band_data (q r : Nat) (bound : 2*stripTotal (r+1) ≤ q) :
    ∃ bands : List (List Nat), bands.length = r+1 ∧ (∀ b ∈ bands,b.sum=q*2) ∧
      ∀ z, (((bands.flatten).map (fun i => 2*i)).count z) =
        (stripTail (2*q) (r+1)).count z + (stripLabels r).count z +
        ((stripLabels r).map (fun i => 2*q-i)).count z +
        (if 2*q-2*stripTotal (r+1)=z then 1 else 0) := by
  simpa only [Nat.mul_two] using strip_band_data_general q q r bound

private theorem any_perfect_canonical {w h k : Nat} (game : PerfectGame w h k) :
    PerfectGame w h (turnCount (h*w)) := by
  have upper {t : Nat} {xs : List Nat} (legal : LegalFrom t xs) :
      xs.sum ≤ (List.range' t xs.length).sum + xs.length := by
    induction xs generalizing t with
    | nil => simp
    | cons a xs ih =>
      have ⟨head,tail⟩ := legal
      have bound := ih tail
      simp only [List.length_cons,List.range'_succ,List.sum_cons]
      omega
  obtain ⟨moves,len,leg,cov⟩ := game
  have total := (perfect_geometry leg cov).1
  have length : (moves.map Rectangle.area).length=k := by simpa using len
  have low := (legal_minimum leg).1
  have high := upper leg
  rw [length,intervalSum,total] at low high
  rw [determineTurnCount (h*w) k low (by rw [triangular]; omega)]
  exact ⟨moves,len,leg,cov⟩

end PackItWide

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace PackItWide

private theorem paired_count (c a : Nat) (xs : List Nat) :
    ((xs.map (fun x => [x,c-x])).flatten).count a =
      xs.count a + (xs.map (fun x => c-x)).count a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.flatten_cons,List.cons_append,List.nil_append,List.count_cons,ih]
    omega

private theorem reflected_count (c a : Nat) (xs : List Nat) (h : ∀ x∈xs, x≤c) :
    (xs.map (fun x => c-x)).count a = if a≤c then xs.count (c-a) else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.count_cons,tail]
    by_cases ha : a≤c
    · have e : ((c-x)==a) = (x==(c-a)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        omega
      simp [ha,e]
    · have ne : c-x≠a := by omega
      simp [ha,ne]

/-- After removing Z and their complements from 1 through 2q, all surviving
complementary pairs form rows of sum 2q. A singleton row holds 2q itself,
and the unused central label is q. -/
theorem strip_complement_rows (q : Nat) (z : List Nat) (hq : 0<q)
    (distinct : z.Nodup) (small : ∀ x∈z,0<x ∧ x<q) :
    ∃ rows : List (List Nat), rows.length = q-z.length ∧
      (∀ row∈rows, row.sum=2*q) ∧
      (rows.flatten ++ z ++ z.map (fun x => 2*q-x) ++ [q]).Perm (List.range' 1 (2*q)) := by
  let low := List.range' 1 (q-1)
  let keep := low.filter (fun x => decide (x∉z))
  have lowMem (a : Nat) : a∈low ↔ 0<a ∧ a<q := by
    simp only [low,List.mem_range'_1]
    omega
  have keepMem (a : Nat) : a∈keep ↔ a∈low ∧ a∉z := by simp [keep]
  have lowND : low.Nodup := List.nodup_range'
  have keepND : keep.Nodup := lowND.filter _
  have partition : (keep ++ z).Perm low := by
    have nd : (keep++z).Nodup := List.nodup_append.mpr ⟨keepND,distinct, fun a ha b hb eq =>
      (keepMem a).mp ha |>.2 (eq ▸ hb)⟩
    apply (List.perm_ext_iff_of_nodup nd lowND).mpr
    intro a
    simp only [List.mem_append,keepMem]
    have hz : a∈z → a∈low := fun h => (lowMem a).mpr (small a h)
    by_cases h : a∈z <;> simp_all
  let rows := [2*q] :: keep.map (fun x => [x,2*q-x])
  refine ⟨rows,?_,?_,?_⟩
  · have card := partition.length_eq
    simp only [List.length_append,low,List.length_range'] at card
    simp only [rows,List.length_cons,List.length_map]
    omega
  · intro row hr
    rcases List.mem_cons.mp hr with rfl | hp
    · simp
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      have := (lowMem x).mp ((keepMem x).mp hx).1
      simp; omega
  · apply List.perm_iff_count.mpr
    intro a
    have counts (i : Nat) : keep.count i + z.count i = low.count i := by
      simpa using partition.count i
    have hb (x : Nat) (hx : x∈keep) : x≤2*q := by
      have := (lowMem x).mp ((keepMem x).mp hx).1; omega
    have hz (x : Nat) (hx : x∈z) : x≤2*q := by have := small x hx; omega
    have c := counts a
    have d := counts (2*q-a)
    simp only [rows,List.flatten_cons,List.cons_append,List.nil_append,List.count_append,
      List.count_cons,List.count_nil,paired_count,reflected_count _ _ keep hb,reflected_count _ _ z hz]
    rw [lowND.count] at c d
    simp only [lowMem] at c d
    simp only [(List.nodup_range' (s:=1) (n:=2*q)).count,List.mem_range'_1,beq_iff_eq]
    grind

end PackItWide
namespace PackItWide

private theorem strip_tail_legal (w j n : Nat) :
    LegalFrom (w+j) ((List.range' j n).map fun k => w+2*stripStep k) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    rw [List.range'_succ,List.map_cons]
    change (_ ∨ _) ∧ _
    exact ⟨by dsimp [stripStep]; omega, by simpa [Nat.add_assoc] using ih (j+1)⟩

/-- Moving the areas at turns x through y-1 up by one replaces x by
a second occurrence of y. The successive extras round up to even increments. -/
theorem strip_chronology (w x y r : Nat) (hx : 0<x) (hxy : x≤y) (hyw : y≤w) :
    ∃ early : List Nat, early.length=w ∧ LegalFrom 1 (early++stripTail w r) ∧
      (x::early).Perm (y::List.range' 1 w) := by
  let a := List.range' 1 (x-1)
  let b := List.range' (x+1) (y-x)
  let c := List.range' (y+1) (w-y)
  let early := a++(b++y::c)
  have ha : a.length=x-1 := List.length_range'
  have hb : b.length=y-x := List.length_range'
  have hc : c.length=w-y := List.length_range'
  have size : early.length=w := by
    simp only [early,List.length_append,List.length_cons,ha,hb,hc]
    omega
  have range : a++x::(b++c)=List.range' 1 w := by
    have hbc : b++c = List.range' (x+1) (w-x) := by
      dsimp [b,c]
      rw [show y+1=(x+1)+(y-x) by omega,List.range'_append_1]
      congr 1 <;> omega
    rw [hbc,← List.range'_succ (s:=x) (n:=w-x)]
    dsimp [a]
    have h := List.range'_append_1 (s:=1) (m:=x-1) (n:=w-x+1)
    rw [show 1+(x-1)=x by omega, show x-1+(w-x+1)=w by omega] at h
    exact h
  refine ⟨early,size,?_,?_⟩
  · have aa : LegalFrom 1 a := by simpa [a] using legal_shift_range 1 (x-1) 0 (by decide)
    have bb : LegalFrom x b := legal_shift_range x (y-x) 1 (by decide)
    have cc : LegalFrom (y+1) c := by
      simpa [c] using legal_shift_range (y+1) (w-y) 0 (by decide)
    have yc : LegalFrom y (y::c) := ⟨Or.inl rfl,cc⟩
    have bc : LegalFrom x (b++y::c) := legal_append bb (by rwa [hb,show x+(y-x)=y by omega])
    have abc : LegalFrom 1 early := legal_append aa (by rwa [ha,show 1+(x-1)=x by omega])
    apply legal_append abc
    rw [size,Nat.add_comm]
    exact strip_tail_legal w 1 r
  · rw [←range]
    apply List.perm_iff_count.mpr
    intro k
    simp only [early,List.count_cons,List.count_append]
    omega

end PackItWide
namespace PackItWide

/-- At every positive number of extra turns, a sufficiently wide even board
has a perfect game obtained by stacking two-row strips above ordinary bars. -/
theorem general_strip_perfect (q k : Nat) (bound : 2*stripTotal (k+1) ≤ q) :
    PerfectGame (2*q) (q+k+2) (turnCount ((q+k+2)*(2*q))) := by
  have minWidth : ∀ j, j ≤ stripTotal j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := strip_step_pos j; rw [stripTotal]; omega
  have positive : 0<q := by have := minWidth (k+1); omega
  obtain ⟨rows,rowsLen,rowSums,rowPerm⟩ := strip_complement_rows q (stripLabels k)
    positive (strip_label_nodup k) (strip_label_bounds bound)
  obtain ⟨bands,bandsLen,bandSums,bandCounts⟩ := strip_band_data q k bound
  let y := 2*q-2*stripTotal (k+1)
  obtain ⟨early,earlyLen,legal,earlyPerm⟩ := strip_chronology (2*q) q y (k+1) positive
    (by dsimp [y]; omega) (by dsimp [y]; omega)
  have order : (rows.flatten ++ bands.flatten.map (fun i => 2*i)).Perm
      (early ++ stripTail (2*q) (k+1)) := by
    apply List.perm_iff_count.mpr
    intro z
    have rowsCount := List.perm_iff_count.mp rowPerm z
    have scheduled := List.perm_iff_count.mp earlyPerm z
    have bandCount := bandCounts z
    simp only [List.count_append,List.count_cons,List.count_nil,Nat.zero_add,beq_iff_eq,y]
      at rowsCount scheduled ⊢
    omega
  have game := bandsGame (2*q) rows bands (early++stripTail (2*q) (k+1)) rowSums
    (by simpa only [Nat.mul_comm] using bandSums) order legal
  have lengthLabels : (stripLabels k).length=k := by simp [stripLabels]
  have height : rows.length+2*bands.length=q+k+2 := by
    rw [rowsLen,lengthLabels,bandsLen]
    have := minWidth (k+1)
    omega
  rw [height] at game
  exact any_perfect_canonical game

end PackItWide

namespace PackItWide

private theorem stripTotalParity (t : Nat) :
    stripTotal (2*t) = t*(t+1) ∧ stripTotal (2*t+1) = (t+1)^2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have step₁ : stripStep (2*t+1+1) = t+1 := by dsimp [stripStep]; omega
    have e₁ : stripTotal (2*(t+1)) = (t+1)*(t+1+1) := by
      rw [show 2*(t+1)=2*t+1+1 by omega,stripTotal,ih.2,step₁]
      grind
    have step₂ : stripStep (2*(t+1)+1) = t+2 := by dsimp [stripStep]; omega
    refine ⟨e₁,?_⟩
    rw [stripTotal,e₁,step₂]
    grind

/-- Closed form for the amount of space required by the r height-two strips. -/
theorem strip_label_formula (r : Nat) : 2*stripTotal r = (r+1)^2/2 := by
  let t := r/2
  obtain ⟨he,ho⟩ := stripTotalParity t
  by_cases even : r=2*t
  · rw [even,he]
    have eq : (2*t+1)^2 = 2*(2*(t*(t+1)))+1 := by grind
    rw [eq]; omega
  · have odd : r=2*t+1 := by dsimp [t] at *; omega
    rw [odd,ho]
    have eq : (2*t+1+1)^2 = 2*(2*((t+1)^2)) := by grind
    rw [eq]; omega

/-- For even width w=2q the number of rows may exceed q by the integer
square root of w+1. The excess is unbounded as the width grows. -/
theorem even_width_sqrt_guarantee (h q : Nat) (hh : 0<h) (hq : 0<q)
    (fit : h ≤ q+(2*q+1).sqrt) : PerfectGame (2*q) h (turnCount (h*(2*q))) := by
  by_cases small : h ≤ q+1
  · exact horizontal_board_perfect h (2*q) hh (by omega) (by omega)
  · let k := h-q-2
    have hs : h=q+k+2 := by dsimp [k]; omega
    have hle : k+2 ≤ (2*q+1).sqrt := by omega
    have sq : (k+2)^2 ≤ 2*q+1 := by
      rw [Nat.pow_two]
      exact Nat.le_trans (Nat.mul_le_mul hle hle) (Nat.sqrt_le _)
    have bound : 2*stripTotal (k+1) ≤ q := by rw [strip_label_formula]; change (k+2)^2/2 ≤ q; omega
    rw [hs]
    exact general_strip_perfect q k bound

end PackItWide
namespace PackItWide
/-- For odd width the complementary pairs have no middle singleton. -/
theorem odd_complement_rows (q : Nat) (z : List Nat)
    (distinct : z.Nodup) (small : ∀ x∈z,0<x ∧ x≤q) :
    ∃ rows : List (List Nat), rows.length = q+1-z.length ∧
      (∀ row∈rows, row.sum=(2*q+1)) ∧
      (rows.flatten ++ z ++ z.map (fun x => (2*q+1)-x)).Perm (List.range' 1 ((2*q+1))) := by
  let low := List.range' 1 q
  let keep := low.filter (fun x => decide (x∉z))
  have lowMem (a : Nat) : a∈low ↔ 0<a ∧ a≤q := by
    simp only [low,List.mem_range'_1]
    omega
  have keepMem (a : Nat) : a∈keep ↔ a∈low ∧ a∉z := by simp [keep]
  have lowND : low.Nodup := List.nodup_range'
  have keepND : keep.Nodup := lowND.filter _
  have partition : (keep ++ z).Perm low := by
    have nd : (keep++z).Nodup := List.nodup_append.mpr ⟨keepND,distinct, fun a ha b hb eq =>
      (keepMem a).mp ha |>.2 (eq ▸ hb)⟩
    apply (List.perm_ext_iff_of_nodup nd lowND).mpr
    intro a
    simp only [List.mem_append,keepMem]
    have hz : a∈z → a∈low := fun h => (lowMem a).mpr (small a h)
    by_cases h : a∈z <;> simp_all
  let rows := [(2*q+1)] :: keep.map (fun x => [x,(2*q+1)-x])
  refine ⟨rows,?_,?_,?_⟩
  · have card := partition.length_eq
    simp only [List.length_append,low,List.length_range'] at card
    simp only [rows,List.length_cons,List.length_map]
    omega
  · intro row hr
    rcases List.mem_cons.mp hr with rfl | hp
    · simp
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      have := (lowMem x).mp ((keepMem x).mp hx).1
      simp; omega
  · apply List.perm_iff_count.mpr
    intro a
    have counts (i : Nat) : keep.count i + z.count i = low.count i := by
      simpa using partition.count i
    have hb (x : Nat) (hx : x∈keep) : x≤(2*q+1) := by
      have := (lowMem x).mp ((keepMem x).mp hx).1; omega
    have hz (x : Nat) (hx : x∈z) : x≤(2*q+1) := by have := small x hx; omega
    have c := counts a
    have d := counts ((2*q+1)-a)
    simp only [rows,List.flatten_cons,List.cons_append,List.nil_append,List.count_append,
      List.count_cons,paired_count,reflected_count _ _ keep hb,reflected_count _ _ z hz]
    rw [lowND.count] at c d
    simp only [lowMem] at c d
    simp only [(List.nodup_range' (s:=1) (n:=(2*q+1))).count,List.mem_range'_1,beq_iff_eq]
    grind

end PackItWide

namespace PackItWide

/-- The missing odd labels associated with the double-height strips. -/
private def oddMarks (r : Nat) : List Nat :=
  (List.range' 1 r).map (fun j => 2*stripTotal j-1)

private theorem odd_marks_nodup (r : Nat) : (oddMarks r).Nodup := by
  change ((List.range' 1 r).map (fun j => 2*stripTotal j-1)).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  apply (List.pairwise_lt_range' (s:=1) (n:=r)).imp
  intro i j lt
  have := strip_increases lt
  omega

private theorem odd_marks_limit (k : Nat) : ∀ t ∈ oddMarks k, 0<t ∧ t<2*stripTotal (k+1)-1 := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  have bounds := List.mem_range'_1.mp hj
  have pos := strip_increases (by omega : 0<j)
  have limit := strip_increases (by omega : j<k+1)
  omega

private theorem odd_marks_next (r : Nat) :
    oddMarks (r+1)=oddMarks r ++ [2*stripTotal (r+1)-1] := by
  simp [oddMarks,List.range'_concat,Nat.add_comm]

private theorem odd_marks_restore (r : Nat) :
    (oddMarks r).map (fun i => i+1) = stripLabels r := by
  change ((List.range' 1 r).map (fun j => 2*stripTotal j-1)).map _ =
    (List.range' 1 r).map _
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have bounds := List.mem_range'_1.mp hj
  have pos := strip_increases (by omega : 0<j)
  dsimp
  omega

private theorem odd_marks_reflect (q r : Nat) :
    (oddMarks r).map (fun i => 2*q+1-i) =
    (stripLabels r).map (fun i => 2*(q+1)-i) := by
  change ((List.range' 1 r).map _).map _ = ((List.range' 1 r).map _).map _
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro j hj
  have bounds := List.mem_range'_1.mp hj
  have pos := strip_increases (by omega : 0<j)
  dsimp
  omega

end PackItWide


namespace PackItWide

private def advanceMarks (xs marks : List Nat) :=
  xs.map (fun t => if t ∈ marks then t+1 else t)

private theorem marked_perm (xs marks : List Nat) :
    (advanceMarks xs marks ++ xs.filter (fun t => decide (t∈marks))).Perm
      (xs ++ (xs.filter (fun t => decide (t∈marks))).map (·+1)) := by
  apply List.perm_iff_count.mpr
  intro z
  induction xs with
  | nil => simp [advanceMarks]
  | cons t xs ih =>
    simp only [advanceMarks,List.count_append] at ih ⊢
    by_cases hm : t∈marks <;>
      simp [hm,List.count_cons] <;> omega

private theorem legal_marks (start n : Nat) (marks : List Nat) :
    LegalFrom start (advanceMarks (List.range' start n) marks) := by
  induction n generalizing start with
  | zero => trivial
  | succ n ih =>
    rw [List.range'_succ]
    exact ⟨by by_cases h : start∈marks <;> simp [h], ih (start+1)⟩

/-- Omit each mark from the ordinary area list, restore its successor for
every mark before the last, and use expanded moves after the last mark. -/
theorem odd_head_schedule (w b : Nat) (marks : List Nat) (hb : 0<b) (hw : b≤w)
    (hn : marks.Nodup) (hmarks : ∀ t∈marks, 0<t ∧ t<b) :
    ∃ early : List Nat, early.length=w-1 ∧ LegalFrom 1 early ∧
      (early ++ (marks++[b])).Perm (List.range' 1 w ++ marks.map (·+1)) := by
  let xs := List.range' 1 (b-1)
  let tail := List.range' (b+1) (w-b)
  let chosen := xs.filter (fun t => decide (t∈marks))
  have p : chosen.Perm marks := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_range' ..).filter _) hn).mpr
    intro a
    simp only [List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro ha
      have ab := hmarks a ha
      exact ⟨by omega,ha⟩
  have count := marked_perm xs marks
  change (advanceMarks xs marks ++ chosen).Perm (xs ++ chosen.map (·+1)) at count
  have pref : (advanceMarks xs marks ++ marks).Perm (xs ++ marks.map (·+1)) :=
    ((p.symm.append_left _).trans count).trans ((p.map _).append_left _)
  have full : xs ++ (b :: tail) = List.range' 1 w := by
    have ht : b::tail = List.range' (1+(b-1)) (w-b+1) := by
      rw [List.range'_succ,show 1+(b-1)=b by omega]
    rw [ht]
    dsimp [xs]
    rw [List.range'_append_1]
    congr 1; omega
  refine ⟨advanceMarks xs marks ++ tail,by simp [advanceMarks,xs,tail]; omega,?_,?_⟩
  · apply legal_append (legal_marks 1 (b-1) marks)
    have e : 1+(advanceMarks xs marks).length = b := by simp [advanceMarks,xs]; omega
    rw [e]
    exact legal_shift_range b (w-b) 1 (by decide)
  · apply List.perm_iff_count.mpr
    intro z
    have c := List.perm_iff_count.mp pref z
    rw [← full]
    simp only [List.count_append,List.count_cons,List.count_nil] at c ⊢
    omega

/-- Odd-width strips supply even areas on the tail beginning at turn w. -/
def oddStripTail (w r : Nat) : List Nat :=
  (List.range' 1 r).map (fun j => w+2*stripStep j-1)

theorem legal_odd_tail (w r : Nat) (hw : 0<w) : LegalFrom w (oddStripTail w r) := by
  have go (n j : Nat) (hj : 0<j) : LegalFrom (w+j-1)
      ((List.range' j n).map (fun t => w+2*stripStep t-1)) := by
    induction n generalizing j with
    | zero => trivial
    | succ n ih =>
      rw [List.range'_succ]
      exact ⟨by dsimp [stripStep]; omega, by
        have next := ih (j+1) (by omega)
        rwa [show w+(j+1)-1 = w+j-1+1 by omega] at next⟩
  exact go r 1 (by decide)

end PackItWide

namespace PackItWide

private theorem odd_tail_transfer (q r : Nat) :
    oddStripTail (2*q+1) r = stripTail (2*q) r := by
  apply List.map_congr_left
  intro j hj
  omega

/-- In odd width, missing low labels are shifted by one until the last
omission. The same band geometry then closes the board. -/
theorem general_odd_strip_perfect (q k : Nat) (bound : 2*stripTotal (k+1) ≤ q+1) :
    PerfectGame (2*q+1) (q+k+2) (turnCount ((q+k+2)*(2*q+1))) := by
  let b := 2*stripTotal (k+1)-1
  have positive : 0<b := by
    have := strip_increases (by omega : 0<k+1)
    dsimp [b]
    omega
  have bBound : b≤q := by dsimp [b];omega
  have small : ∀ t∈oddMarks (k+1), 0<t ∧ t≤q := by
    rw [odd_marks_next]
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · have ⟨p,lt⟩ := odd_marks_limit k t h
      exact ⟨p,by dsimp [b] at bBound; omega⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨positive,bBound⟩
  obtain ⟨rows,rowsLen,rowSums,rowPerm⟩ := odd_complement_rows q (oddMarks (k+1))
    (odd_marks_nodup (k+1)) small
  obtain ⟨bands,bandsLen,bandSums,bandCounts⟩ := strip_band_data_general q (q+1) k bound
  obtain ⟨early,earlyLen,headLegal,earlyPerm⟩ := odd_head_schedule (2*q+1) b (oddMarks k)
    positive (by omega) (odd_marks_nodup k) (odd_marks_limit k)
  let word := early ++ oddStripTail (2*q+1) (k+1)
  have legal : LegalFrom 1 word := by
    apply legal_append headLegal
    rw [show 1+early.length=2*q+1 by omega]
    exact legal_odd_tail _ _ (by omega)
  have order : (rows.flatten ++ bands.flatten.map (fun i => 2*i)).Perm word := by
    apply List.perm_iff_count.mpr
    intro z
    have rowsCount := List.perm_iff_count.mp rowPerm z
    have earlyCount := List.perm_iff_count.mp earlyPerm z
    have bandCount := bandCounts z
    rw [odd_marks_reflect,strip_labels_next,odd_marks_next] at rowsCount
    rw [odd_marks_restore] at earlyCount
    simp only [word, odd_tail_transfer,List.map_append,List.map_cons,List.map_nil,
      List.count_append,List.count_cons,List.count_nil,Nat.zero_add,beq_iff_eq,b] at rowsCount earlyCount ⊢
    omega
  have game := bandsGame (2*q+1) rows bands word rowSums
    (by rw [show 2*q+1=q+(q+1) by omega]; exact bandSums) order legal
  have labelsLen : (oddMarks (k+1)).length=k+1 := by simp [oddMarks]
  have leTotal : ∀ j,j≤stripTotal j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := strip_step_pos j; rw [stripTotal]; omega
  have height : rows.length+2*bands.length=q+k+2 := by
    rw [rowsLen,labelsLen,bandsLen]
    have := leTotal (k+1)
    omega
  rw [height] at game
  exact any_perfect_canonical game

end PackItWide


namespace PackItWide

/-- Odd widths have an additional unit under the square root because the
first omitted label in each strip is odd. -/
theorem odd_width_sqrt_guarantee (h q : Nat) (hh : 0<h)
    (fit : h ≤ q+(2*q+3).sqrt) : PerfectGame (2*q+1) h (turnCount (h*(2*q+1))) := by
  by_cases small : h≤q+1
  · exact horizontal_board_perfect h (2*q+1) hh (by omega) (by omega)
  · let k := h-q-2
    have hs : h=q+k+2 := by dsimp [k]; omega
    have le : k+2 ≤ (2*q+3).sqrt := by omega
    have sq : (k+2)^2 ≤ 2*q+3 := by
      rw [Nat.pow_two]
      exact Nat.le_trans (Nat.mul_le_mul le le) (Nat.sqrt_le _)
    have bound : 2*stripTotal (k+1) ≤ q+1 := by
      rw [strip_label_formula]
      change (k+2)^2/2 ≤ q+1
      omega
    rw [hs]
    exact general_odd_strip_perfect q k bound

/-- At each width the guaranteed excess over half the width grows on the
order of its square root, uniformly over both parities. -/
theorem sqrt_width_guarantee (h w : Nat) (hh : 0<h) (hw : 0<w)
    (fit : h ≤ w/2 + (w+1+w%2).sqrt) :
    PerfectGame w h (turnCount (h*w)) := by
  let q := w/2
  by_cases e : w=2*q
  · have hwq : 0<q := by omega
    have m : w%2=0 := by omega
    have sum : w+1+w%2=2*q+1 := by omega
    rw [sum] at fit
    rw [e]
    exact even_width_sqrt_guarantee h q hh hwq fit
  · have o : w=2*q+1 := by dsimp [q] at *; omega
    have m : w%2=1 := by omega
    have sum : w+1+w%2=2*q+3 := by omega
    rw [sum] at fit
    rw [o]
    exact odd_width_sqrt_guarantee h q hh fit

end PackItWide
