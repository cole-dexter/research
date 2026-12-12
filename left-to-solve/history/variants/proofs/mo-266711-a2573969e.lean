import OMAStatements.S_mo_266711

theorem OMA.solution : type_of% @OMA.S_mo_266711.main := by
  intro α β a c ha hc hcase
  have hare : a.re = α.re + β.re := by rw [← ha]; simp
  have haim : a.im = α.im + β.im := by rw [← ha]; simp
  have hcre : c.re = α.re * β.re - α.im * β.im := by rw [← hc]; simp
  have hcim : c.im = α.re * β.im + α.im * β.re := by rw [← hc]; simp
  have hns : Complex.normSq c = c.re * c.re + c.im * c.im := Complex.normSq_apply c
  constructor
  · intro hb
    have hbre : β.re = α.re := by rw [hb]; simp
    have hbim : β.im = -α.im := by rw [hb]; simp
    rw [hbre] at hare hcre hcim
    rw [hbim] at haim hcre hcim
    rcases hcase with h0 | h1
    · left
      have hr : c.re = 0 := by rw [h0]; simp
      have h1 : α.re = 0 := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
      have h2 : α.im = 0 := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
      refine ⟨h0, Complex.ext ?_ ?_⟩
      · simp [hare, h1]
      · simp [haim]
    · right
      have hci : c.im = 0 := by rw [hcim]; ring
      have hcr : c.re = 1 := by
        rw [hns, hci] at h1
        have hpos : 0 ≤ c.re := by rw [hcre]; nlinarith [sq_nonneg α.re, sq_nonneg α.im]
        nlinarith
      refine ⟨Complex.ext (by simp [hcr]) (by simp [hci]), by rw [haim]; ring, ?_⟩
      rw [hare]
      nlinarith [sq_nonneg α.im]
  · rintro (⟨h0, ha0⟩ | ⟨h1, him, hre⟩)
    · have hab : α * β = 0 := by rw [hc, h0]
      rcases mul_eq_zero.mp hab with hα | hβ
      · have : β = 0 := by rw [hα, ha0] at ha; simpa using ha
        rw [this, hα]; simp
      · have : α = 0 := by rw [hβ, ha0] at ha; simpa using ha
        rw [this, hβ]; simp
    · have hcr : c.re = 1 := by rw [h1]; simp
      have hci : c.im = 0 := by rw [h1]; simp
      -- β.im = -α.im and β.re = α.re
      have e1 : β.im = -α.im := by linarith
      rw [e1] at hcre hcim
      have hy : α.im * (β.re - α.re) = 0 := by nlinarith
      have hreb : β.re = α.re := by
        rcases mul_eq_zero.mp hy with hy0 | hd
        · -- α, β real: x*(r-x) = 1 with discriminant ≤ 0
          rw [hy0] at hcre
          have hp : α.re * β.re = 1 := by simp at hcre; linarith
          have hq : (α.re - β.re) ^ 2 = a.re ^ 2 - 4 := by
            rw [hare]; linear_combination (-4) * hp
          have : (α.re - β.re) ^ 2 = 0 := by nlinarith [sq_nonneg (α.re - β.re)]
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
          linarith
        · linarith
      apply Complex.ext
      · simp [hreb]
      · simp [e1]
