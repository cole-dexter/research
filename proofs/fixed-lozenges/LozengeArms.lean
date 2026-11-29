import LozengeGeometry

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace LozengeGeometry

/-- A path from a triangular face to a downward face of the honeycomb.
False denotes a downward initial face and true an upward initial face. -/
inductive DownArm : Bool → Point → ℕ → Point → Prop
  | nil (p : Point) : DownArm false p 0 p
  | down {p o a : Point} {n : ℕ} (orientation : Orientation o)
      (tail : DownArm true (p+o) n a) : DownArm false p (n+1) a
  | up {p o a : Point} {n : ℕ} (orientation : Orientation o)
      (tail : DownArm false p n a) : DownArm true (p+o) (n+1) a

/-- An arm from a downward vertex has length 2j. From an upward vertex it
has length 2j+1, and the extra step can decrease one coordinate by one. -/
theorem arm_displacements {up : Bool} {m a : Point} {n : ℕ} (arm : DownArm up m n a) :
    ∃ j : ℕ, n=2*j+(if up then 1 else 0) ∧
      m.1-a.1 ≤ (j:ℤ)+(if up then 1 else 0) ∧
      m.2-a.2 ≤ (j:ℤ)+(if up then 1 else 0) ∧
      (a.1+a.2)-(m.1+m.2) ≤ j := by
  induction arm with
  | nil p => exact ⟨0,by simp⟩
  | @down p o a n orient tail ih =>
    obtain ⟨j,hn,hx,hy,hd⟩ := ih
    refine ⟨j+1,?_⟩
    rcases orient with rfl|rfl|rfl <;> dsimp at * <;> omega
  | @up p o a n orient tail ih =>
    obtain ⟨j,hn,hx,hy,hd⟩ := ih
    refine ⟨j,?_⟩
    rcases orient with rfl|rfl|rfl <;> dsimp at * <;> omega

/-- If three paths from one honeycomb vertex reach the three coordinate
extrema of the downward offsets and use at most k edges altogether, their
span is at most ceil(k/2). The paths may have zero length. -/
theorem median_arm_span (s : Finset Point) (h : s.Nonempty) {up : Bool} {m a b c : Point}
    {p q r k : ℕ} (ha : a∈s) (hb : b∈s) (hc : c∈s)
    (extrema : ∀ x∈s, a.1≤x.1 ∧ b.2≤x.2 ∧ x.1+x.2≤c.1+c.2)
    (A : DownArm up m p a) (B : DownArm up m q b) (C : DownArm up m r c)
    (lengths : p+q+r ≤ k) : (span s h).toNat ≤ (k+1)/2 := by
  rw [span_eq_of_extrema s h ha hb hc extrema]
  obtain ⟨i,hp,hx,_,_⟩ := arm_displacements A
  obtain ⟨j,hq,_,hy,_⟩ := arm_displacements B
  obtain ⟨l,hr,_,_,hd⟩ := arm_displacements C
  cases up <;> dsimp at * <;> omega

end LozengeGeometry
