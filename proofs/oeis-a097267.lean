import OMAStatements.S_oeis_a097267

namespace OMA.A097267Proof

open OMA.S_oeis_a097267

/-!
## Part 1: Hurwitz Quaternions and Right-Euclidean Division

We represent a Hurwitz integer `(a + b*i + c*j + d*k) / 2` by four integers `(a, b, c, d)`
with `a % 2 = b % 2 = c % 2 = d % 2`.
-/

structure Hurwitz where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  par1 : a % 2 = b % 2
  par2 : b % 2 = c % 2
  par3 : c % 2 = d % 2

namespace Hurwitz

theorem ext {x y : Hurwitz} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

instance : DecidableEq Hurwitz := fun x y =>
  if h : x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d then
    isTrue (ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    isFalse (fun hxy => h (by subst hxy; exact ⟨rfl, rfl, rfl, rfl⟩))

def lipschitz (a b c d : ℤ) : Hurwitz :=
  ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩

def ofInt (n : ℤ) : Hurwitz := lipschitz n 0 0 0

def iH : Hurwitz := lipschitz 0 1 0 0
def jH : Hurwitz := lipschitz 0 0 1 0
def kH : Hurwitz := lipschitz 0 0 0 1
def ωH : Hurwitz := ⟨1, 1, 1, 1, rfl, rfl, rfl⟩

instance : Zero Hurwitz := ⟨⟨0, 0, 0, 0, rfl, rfl, rfl⟩⟩
instance : One Hurwitz := ⟨ofInt 1⟩

instance : Neg Hurwitz := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d,
  by have := x.par1; omega, by have := x.par2; omega, by have := x.par3; omega⟩⟩

instance : Add Hurwitz := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
  by have := x.par1; have := y.par1; omega,
  by have := x.par2; have := y.par2; omega,
  by have := x.par3; have := y.par3; omega⟩⟩

instance : Sub Hurwitz := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d,
  by have := x.par1; have := y.par1; omega,
  by have := x.par2; have := y.par2; omega,
  by have := x.par3; have := y.par3; omega⟩⟩

private lemma mul_par_aux {a1 b1 c1 d1 a2 b2 c2 d2 : ℤ}
    (p1 : a1 % 2 = b1 % 2) (p2 : b1 % 2 = c1 % 2) (p3 : c1 % 2 = d1 % 2)
    (q1 : a2 % 2 = b2 % 2) (q2 : b2 % 2 = c2 % 2) (q3 : c2 % 2 = d2 % 2) :
    (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2) % 2 = 0 ∧
    (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) % 2 = 0 ∧
    (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) % 2 = 0 ∧
    (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) % 2 = 0 ∧
    ((a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2) / 2) % 2 =
      ((a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) / 2) % 2 ∧
    ((a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) / 2) % 2 =
      ((a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) / 2) % 2 ∧
    ((a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) / 2) % 2 =
      ((a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) / 2) % 2 := by
  have hcheck : ∀ (n0 n1 n2 n3 q0 q1 q2 q3 s : ℤ),
      n0 = 2 * (2 * q0 + s) → n1 = 2 * (2 * q1 + s) →
      n2 = 2 * (2 * q2 + s) → n3 = 2 * (2 * q3 + s) →
      n0 % 2 = 0 ∧ n1 % 2 = 0 ∧ n2 % 2 = 0 ∧ n3 % 2 = 0 ∧
      (n0 / 2) % 2 = (n1 / 2) % 2 ∧ (n1 / 2) % 2 = (n2 / 2) % 2 ∧
      (n2 / 2) % 2 = (n3 / 2) % 2 := by
    intro n0 n1 n2 n3 q0 q1 q2 q3 s h0 h1 h2 h3
    subst h0 h1 h2 h3
    omega
  set r1 := a1 % 2; set r2 := a2 % 2
  have hr1 : r1 = 0 ∨ r1 = 1 := by omega
  have hr2 : r2 = 0 ∨ r2 = 1 := by omega
  set A1 := a1 / 2; set B1 := b1 / 2; set C1 := c1 / 2; set D1 := d1 / 2
  set A2 := a2 / 2; set B2 := b2 / 2; set C2 := c2 / 2; set D2 := d2 / 2
  have ha1 : a1 = 2 * A1 + r1 := by omega
  have hb1 : b1 = 2 * B1 + r1 := by omega
  have hc1 : c1 = 2 * C1 + r1 := by omega
  have hd1 : d1 = 2 * D1 + r1 := by omega
  have ha2 : a2 = 2 * A2 + r2 := by omega
  have hb2 : b2 = 2 * B2 + r2 := by omega
  have hc2 : c2 = 2 * C2 + r2 := by omega
  have hd2 : d2 = 2 * D2 + r2 := by omega
  rcases hr1 with hr1 | hr1 <;> rcases hr2 with hr2 | hr2 <;>
    rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2, hr1, hr2]
  · exact hcheck _ _ _ _
      (A1 * A2 - B1 * B2 - C1 * C2 - D1 * D2)
      (A1 * B2 + B1 * A2 + C1 * D2 - D1 * C2)
      (A1 * C2 - B1 * D2 + C1 * A2 + D1 * B2)
      (A1 * D2 + B1 * C2 - C1 * B2 + D1 * A2)
      0 (by ring) (by ring) (by ring) (by ring)
  · exact hcheck _ _ _ _
      (A1 * A2 - B1 * B2 - C1 * C2 - D1 * D2 - B1 - C1 - D1)
      (A1 * B2 + B1 * A2 + C1 * D2 - D1 * C2 - D1)
      (A1 * C2 - B1 * D2 + C1 * A2 + D1 * B2 - B1)
      (A1 * D2 + B1 * C2 - C1 * B2 + D1 * A2 - C1)
      (A1 + B1 + C1 + D1) (by ring) (by ring) (by ring) (by ring)
  · exact hcheck _ _ _ _
      (A1 * A2 - B1 * B2 - C1 * C2 - D1 * D2 - B2 - C2 - D2)
      (A1 * B2 + B1 * A2 + C1 * D2 - D1 * C2 - C2)
      (A1 * C2 - B1 * D2 + C1 * A2 + D1 * B2 - D2)
      (A1 * D2 + B1 * C2 - C1 * B2 + D1 * A2 - B2)
      (A2 + B2 + C2 + D2) (by ring) (by ring) (by ring) (by ring)
  · exact hcheck _ _ _ _
      (A1 * A2 - B1 * B2 - C1 * C2 - D1 * D2 - B1 - B2 - C1 - C2 - D1 - D2 - 1)
      (A1 * B2 + B1 * A2 + C1 * D2 - D1 * C2 - D1 - C2)
      (A1 * C2 - B1 * D2 + C1 * A2 + D1 * B2 - B1 - D2)
      (A1 * D2 + B1 * C2 - C1 * B2 + D1 * A2 - C1 - B2)
      (A1 + B1 + C1 + D1 + A2 + B2 + C2 + D2 + 1) (by ring) (by ring) (by ring) (by ring)

instance : Mul Hurwitz := ⟨fun x y =>
  have h := mul_par_aux x.par1 x.par2 x.par3 y.par1 y.par2 y.par3
  ⟨(x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d) / 2,
   (x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c) / 2,
   (x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b) / 2,
   (x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a) / 2,
   h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

def conj (x : Hurwitz) : Hurwitz :=
  ⟨x.a, -x.b, -x.c, -x.d,
   by have := x.par1; omega, by have := x.par2; omega, by have := x.par3; omega⟩

lemma two_mul_a (x y : Hurwitz) :
    2 * (x * y).a = x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d := by
  have h := (mul_par_aux x.par1 x.par2 x.par3 y.par1 y.par2 y.par3).1
  change 2 * ((x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d) / 2) = _
  omega

lemma two_mul_b (x y : Hurwitz) :
    2 * (x * y).b = x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c := by
  have h := (mul_par_aux x.par1 x.par2 x.par3 y.par1 y.par2 y.par3).2.1
  change 2 * ((x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c) / 2) = _
  omega

lemma two_mul_c (x y : Hurwitz) :
    2 * (x * y).c = x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b := by
  have h := (mul_par_aux x.par1 x.par2 x.par3 y.par1 y.par2 y.par3).2.2.1
  change 2 * ((x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b) / 2) = _
  omega

lemma two_mul_d (x y : Hurwitz) :
    2 * (x * y).d = x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a := by
  have h := (mul_par_aux x.par1 x.par2 x.par3 y.par1 y.par2 y.par3).2.2.2.1
  change 2 * ((x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a) / 2) = _
  omega

lemma ext_mul_four {x y : Hurwitz}
    (ha : 4 * x.a = 4 * y.a) (hb : 4 * x.b = 4 * y.b)
    (hc : 4 * x.c = 4 * y.c) (hd : 4 * x.d = 4 * y.d) : x = y :=
  ext (by omega) (by omega) (by omega) (by omega)

lemma ext_mul_two {x y : Hurwitz}
    (ha : 2 * x.a = 2 * y.a) (hb : 2 * x.b = 2 * y.b)
    (hc : 2 * x.c = 2 * y.c) (hd : 2 * x.d = 2 * y.d) : x = y :=
  ext (by omega) (by omega) (by omega) (by omega)

instance : Ring Hurwitz where
  add_assoc x y z := ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero x := ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm x y := ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  one_mul x := ext_mul_two
    (by rw [two_mul_a]; change (2 * 1) * x.a - (2 * 0) * x.b - (2 * 0) * x.c - (2 * 0) * x.d = 2 * x.a; ring)
    (by rw [two_mul_b]; change (2 * 1) * x.b + (2 * 0) * x.a + (2 * 0) * x.d - (2 * 0) * x.c = 2 * x.b; ring)
    (by rw [two_mul_c]; change (2 * 1) * x.c - (2 * 0) * x.d + (2 * 0) * x.a + (2 * 0) * x.b = 2 * x.c; ring)
    (by rw [two_mul_d]; change (2 * 1) * x.d + (2 * 0) * x.c - (2 * 0) * x.b + (2 * 0) * x.a = 2 * x.d; ring)
  mul_one x := ext_mul_two
    (by rw [two_mul_a]; change x.a * (2 * 1) - x.b * (2 * 0) - x.c * (2 * 0) - x.d * (2 * 0) = 2 * x.a; ring)
    (by rw [two_mul_b]; change x.a * (2 * 0) + x.b * (2 * 1) + x.c * (2 * 0) - x.d * (2 * 0) = 2 * x.b; ring)
    (by rw [two_mul_c]; change x.a * (2 * 0) - x.b * (2 * 0) + x.c * (2 * 1) + x.d * (2 * 0) = 2 * x.c; ring)
    (by rw [two_mul_d]; change x.a * (2 * 0) + x.b * (2 * 0) - x.c * (2 * 0) + x.d * (2 * 1) = 2 * x.d; ring)
  zero_mul x := ext_mul_two
    (by rw [two_mul_a]; change 0 * x.a - 0 * x.b - 0 * x.c - 0 * x.d = 2 * 0; ring)
    (by rw [two_mul_b]; change 0 * x.b + 0 * x.a + 0 * x.d - 0 * x.c = 2 * 0; ring)
    (by rw [two_mul_c]; change 0 * x.c - 0 * x.d + 0 * x.a + 0 * x.b = 2 * 0; ring)
    (by rw [two_mul_d]; change 0 * x.d + 0 * x.c - 0 * x.b + 0 * x.a = 2 * 0; ring)
  mul_zero x := ext_mul_two
    (by rw [two_mul_a]; change x.a * 0 - x.b * 0 - x.c * 0 - x.d * 0 = 2 * 0; ring)
    (by rw [two_mul_b]; change x.a * 0 + x.b * 0 + x.c * 0 - x.d * 0 = 2 * 0; ring)
    (by rw [two_mul_c]; change x.a * 0 - x.b * 0 + x.c * 0 + x.d * 0 = 2 * 0; ring)
    (by rw [two_mul_d]; change x.a * 0 + x.b * 0 - x.c * 0 + x.d * 0 = 2 * 0; ring)
  mul_assoc x y z := ext_mul_four
    (by
      have h1 := two_mul_a (x * y) z; have h2 := two_mul_a x (y * z)
      have ha1 := two_mul_a x y; have hb1 := two_mul_b x y; have hc1 := two_mul_c x y; have hd1 := two_mul_d x y
      have ha2 := two_mul_a y z; have hb2 := two_mul_b y z; have hc2 := two_mul_c y z; have hd2 := two_mul_d y z
      linear_combination 2 * h1 - 2 * h2 + z.a * ha1 - z.b * hb1 - z.c * hc1 - z.d * hd1 -
        x.a * ha2 + x.b * hb2 + x.c * hc2 + x.d * hd2)
    (by
      have h1 := two_mul_b (x * y) z; have h2 := two_mul_b x (y * z)
      have ha1 := two_mul_a x y; have hb1 := two_mul_b x y; have hc1 := two_mul_c x y; have hd1 := two_mul_d x y
      have ha2 := two_mul_a y z; have hb2 := two_mul_b y z; have hc2 := two_mul_c y z; have hd2 := two_mul_d y z
      linear_combination 2 * h1 - 2 * h2 + z.b * ha1 + z.a * hb1 + z.d * hc1 - z.c * hd1 -
        x.a * hb2 - x.b * ha2 - x.c * hd2 + x.d * hc2)
    (by
      have h1 := two_mul_c (x * y) z; have h2 := two_mul_c x (y * z)
      have ha1 := two_mul_a x y; have hb1 := two_mul_b x y; have hc1 := two_mul_c x y; have hd1 := two_mul_d x y
      have ha2 := two_mul_a y z; have hb2 := two_mul_b y z; have hc2 := two_mul_c y z; have hd2 := two_mul_d y z
      linear_combination 2 * h1 - 2 * h2 + z.c * ha1 - z.d * hb1 + z.a * hc1 + z.b * hd1 -
        x.a * hc2 + x.b * hd2 - x.c * ha2 - x.d * hb2)
    (by
      have h1 := two_mul_d (x * y) z; have h2 := two_mul_d x (y * z)
      have ha1 := two_mul_a x y; have hb1 := two_mul_b x y; have hc1 := two_mul_c x y; have hd1 := two_mul_d x y
      have ha2 := two_mul_a y z; have hb2 := two_mul_b y z; have hc2 := two_mul_c y z; have hd2 := two_mul_d y z
      linear_combination 2 * h1 - 2 * h2 + z.d * ha1 + z.c * hb1 - z.b * hc1 + z.a * hd1 -
        x.a * hd2 - x.b * hc2 + x.c * hb2 - x.d * ha2)
  left_distrib x y z := ext_mul_two
    (by
      have h1 := two_mul_a x (y + z); have h2 := two_mul_a x y; have h3 := two_mul_a x z
      change 2 * (x * (y + z)).a = x.a * (y.a + z.a) - x.b * (y.b + z.b) - x.c * (y.c + z.c) - x.d * (y.d + z.d) at h1
      change 2 * (x * (y + z)).a = 2 * ((x * y).a + (x * z).a)
      linear_combination h1 - h2 - h3)
    (by
      have h1 := two_mul_b x (y + z); have h2 := two_mul_b x y; have h3 := two_mul_b x z
      change 2 * (x * (y + z)).b = x.a * (y.b + z.b) + x.b * (y.a + z.a) + x.c * (y.d + z.d) - x.d * (y.c + z.c) at h1
      change 2 * (x * (y + z)).b = 2 * ((x * y).b + (x * z).b)
      linear_combination h1 - h2 - h3)
    (by
      have h1 := two_mul_c x (y + z); have h2 := two_mul_c x y; have h3 := two_mul_c x z
      change 2 * (x * (y + z)).c = x.a * (y.c + z.c) - x.b * (y.d + z.d) + x.c * (y.a + z.a) + x.d * (y.b + z.b) at h1
      change 2 * (x * (y + z)).c = 2 * ((x * y).c + (x * z).c)
      linear_combination h1 - h2 - h3)
    (by
      have h1 := two_mul_d x (y + z); have h2 := two_mul_d x y; have h3 := two_mul_d x z
      change 2 * (x * (y + z)).d = x.a * (y.d + z.d) + x.b * (y.c + z.c) - x.c * (y.b + z.b) + x.d * (y.a + z.a) at h1
      change 2 * (x * (y + z)).d = 2 * ((x * y).d + (x * z).d)
      linear_combination h1 - h2 - h3)
  right_distrib x y z := ext_mul_two
    (by
      have h1 := two_mul_a (x + y) z; have h2 := two_mul_a x z; have h3 := two_mul_a y z
      change 2 * ((x + y) * z).a = (x.a + y.a) * z.a - (x.b + y.b) * z.b - (x.c + y.c) * z.c - (x.d + y.d) * z.d at h1
      change 2 * ((x + y) * z).a = 2 * ((x * z).a + (y * z).a)
      linear_combination h1 - h2 - h3)
    (by
      have h1 := two_mul_b (x + y) z; have h2 := two_mul_b x z; have h3 := two_mul_b y z
      change 2 * ((x + y) * z).b = (x.a + y.a) * z.b + (x.b + y.b) * z.a + (x.c + y.c) * z.d - (x.d + y.d) * z.c at h1
      change 2 * ((x + y) * z).b = 2 * ((x * z).b + (y * z).b)
      linear_combination h1 - h2 - h3)
    (by
      have h1 := two_mul_c (x + y) z; have h2 := two_mul_c x z; have h3 := two_mul_c y z
      change 2 * ((x + y) * z).c = (x.a + y.a) * z.c - (x.b + y.b) * z.d + (x.c + y.c) * z.a + (x.d + y.d) * z.b at h1
      change 2 * ((x + y) * z).c = 2 * ((x * z).c + (y * z).c)
      linear_combination h1 - h2 - h3)
    (by
      have h1 := two_mul_d (x + y) z; have h2 := two_mul_d x z; have h3 := two_mul_d y z
      change 2 * ((x + y) * z).d = (x.a + y.a) * z.d + (x.b + y.b) * z.c - (x.c + y.c) * z.b + (x.d + y.d) * z.a at h1
      change 2 * ((x + y) * z).d = 2 * ((x * z).d + (y * z).d)
      linear_combination h1 - h2 - h3)

def norm (x : Hurwitz) : ℕ := ((x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) / 4).toNat

lemma four_mul_norm (x : Hurwitz) :
    4 * (x.norm : ℤ) = x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 := by
  have h1 := x.par1; have h2 := x.par2; have h3 := x.par3
  set r := x.a % 2
  have hr : r = 0 ∨ r = 1 := by omega
  have ha : x.a = 2 * (x.a / 2) + r := by omega
  have hb : x.b = 2 * (x.b / 2) + r := by omega
  have hc : x.c = 2 * (x.c / 2) + r := by omega
  have hd : x.d = 2 * (x.d / 2) + r := by omega
  have hmod : (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) % 4 = 0 := by
    have h4m : ∀ t q : ℤ, t = 4 * q → t % 4 = 0 := fun t q h => by omega
    rcases hr with hr | hr <;> rw [ha, hb, hc, hd, hr]
    · exact h4m _ ((x.a / 2) ^ 2 + (x.b / 2) ^ 2 + (x.c / 2) ^ 2 + (x.d / 2) ^ 2) (by ring)
    · exact h4m _ ((x.a / 2) ^ 2 + (x.b / 2) ^ 2 + (x.c / 2) ^ 2 + (x.d / 2) ^ 2 +
        (x.a / 2) + (x.b / 2) + (x.c / 2) + (x.d / 2) + 1) (by ring)
  have hnn : 0 ≤ (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) / 4 := by
    have : 0 ≤ x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 :=
      add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
    omega
  simp only [norm, Int.toNat_of_nonneg hnn]
  omega

lemma norm_mul (x y : Hurwitz) : (x * y).norm = x.norm * y.norm := by
  zify
  have hxy := four_mul_norm (x * y)
  have hx := four_mul_norm x
  have hy := four_mul_norm y
  have ha := two_mul_a x y; have hb := two_mul_b x y
  have hc := two_mul_c x y; have hd := two_mul_d x y
  have h16 : (16 : ℤ) * ((x * y).norm : ℤ) = 16 * ((x.norm : ℤ) * (y.norm : ℤ)) := by
    calc 16 * ((x * y).norm : ℤ)
        = (2 * (x * y).a) ^ 2 + (2 * (x * y).b) ^ 2 + (2 * (x * y).c) ^ 2 + (2 * (x * y).d) ^ 2 := by
          linear_combination 4 * hxy
      _ = (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) * (y.a ^ 2 + y.b ^ 2 + y.c ^ 2 + y.d ^ 2) := by
          rw [ha, hb, hc, hd]; ring
      _ = 16 * ((x.norm : ℤ) * (y.norm : ℤ)) := by
          rw [← hx, ← hy]; ring
  omega

lemma norm_conj (x : Hurwitz) : x.conj.norm = x.norm := by
  zify
  have h1 := four_mul_norm x.conj
  have h2 := four_mul_norm x
  change 4 * (x.conj.norm : ℤ) = x.a ^ 2 + (-x.b) ^ 2 + (-x.c) ^ 2 + (-x.d) ^ 2 at h1
  linarith

lemma norm_ofInt (n : ℤ) : (ofInt n).norm = n.natAbs ^ 2 := by
  have h := four_mul_norm (ofInt n)
  change 4 * ((ofInt n).norm : ℤ) = (2 * n) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 at h
  have hsq : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
    push_cast; exact Int.natAbs_sq n
  have heq : ((ofInt n).norm : ℤ) = ((n.natAbs ^ 2 : ℕ) : ℤ) := by linarith
  exact Int.ofNat.inj heq

lemma norm_lipschitz (a b c d : ℤ) :
    ((lipschitz a b c d).norm : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have h := four_mul_norm (lipschitz a b c d)
  change 4 * ((lipschitz a b c d).norm : ℤ) = (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 + (2 * d) ^ 2 at h
  linarith

lemma norm_zero : (0 : Hurwitz).norm = 0 := by rfl
lemma norm_one : (1 : Hurwitz).norm = 1 := by
  have := norm_ofInt 1; simpa [One.one] using this
lemma norm_iH : iH.norm = 1 := by
  have := norm_lipschitz 0 1 0 0; change ((iH.norm : ℤ)) = _ at this; omega
lemma norm_jH : jH.norm = 1 := by
  have := norm_lipschitz 0 0 1 0; change ((jH.norm : ℤ)) = _ at this; omega
lemma norm_kH : kH.norm = 1 := by
  have := norm_lipschitz 0 0 0 1; change ((kH.norm : ℤ)) = _ at this; omega
lemma norm_ωH : ωH.norm = 1 := by
  have := four_mul_norm ωH; change 4 * (ωH.norm : ℤ) = 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 at this; omega

lemma norm_eq_zero_iff (x : Hurwitz) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm x
    rw [h] at h4
    have hsq : ∀ t : ℤ, t ^ 2 ≤ 0 → t = 0 := fun t ht => by
      have := sq_nonneg t
      have ht0 : t ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ht0
    have hna := sq_nonneg x.a; have hnb := sq_nonneg x.b
    have hnc := sq_nonneg x.c; have hnd := sq_nonneg x.d
    exact ext (hsq _ (by linarith)) (hsq _ (by linarith)) (hsq _ (by linarith)) (hsq _ (by linarith))
  · rintro rfl; rfl

lemma conj_conj (x : Hurwitz) : x.conj.conj = x :=
  ext rfl (neg_neg _) (neg_neg _) (neg_neg _)

lemma conj_add (x y : Hurwitz) : (x + y).conj = x.conj + y.conj :=
  ext rfl (neg_add _ _) (neg_add _ _) (neg_add _ _)

lemma conj_neg (x : Hurwitz) : (-x).conj = -x.conj :=
  ext rfl rfl rfl rfl

lemma conj_sub (x y : Hurwitz) : (x - y).conj = x.conj - y.conj := by
  rw [sub_eq_add_neg, conj_add, conj_neg, ← sub_eq_add_neg]

lemma conj_ofInt (n : ℤ) : (ofInt n).conj = ofInt n :=
  ext rfl (by simp [conj, ofInt, lipschitz]) (by simp [conj, ofInt, lipschitz]) (by simp [conj, ofInt, lipschitz])

lemma conj_mul (x y : Hurwitz) : (x * y).conj = y.conj * x.conj := ext_mul_two
  (by rw [two_mul_a]; change 2 * (x * y).a = _; rw [two_mul_a]; change _ = y.a * x.a - (-y.b) * (-x.b) - (-y.c) * (-x.c) - (-y.d) * (-x.d); ring)
  (by rw [two_mul_b]; change 2 * (-(x * y).b) = _; rw [mul_neg, two_mul_b]; change _ = y.a * (-x.b) + (-y.b) * x.a + (-y.c) * (-x.d) - (-y.d) * (-x.c); ring)
  (by rw [two_mul_c]; change 2 * (-(x * y).c) = _; rw [mul_neg, two_mul_c]; change _ = y.a * (-x.c) - (-y.b) * (-x.d) + (-y.c) * x.a + (-y.d) * (-x.b); ring)
  (by rw [two_mul_d]; change 2 * (-(x * y).d) = _; rw [mul_neg, two_mul_d]; change _ = y.a * (-x.d) + (-y.b) * (-x.c) - (-y.c) * (-x.b) + (-y.d) * x.a; ring)

lemma mul_conj_self (x : Hurwitz) : x * x.conj = ofInt x.norm := ext_mul_two
  (by
    rw [two_mul_a]
    change x.a * x.a - x.b * (-x.b) - x.c * (-x.c) - x.d * (-x.d) = 2 * (2 * (x.norm : ℤ))
    have h := four_mul_norm x; linarith)
  (by rw [two_mul_b]; change x.a * (-x.b) + x.b * x.a + x.c * (-x.d) - x.d * (-x.c) = 0; ring)
  (by rw [two_mul_c]; change x.a * (-x.c) - x.b * (-x.d) + x.c * x.a + x.d * (-x.b) = 0; ring)
  (by rw [two_mul_d]; change x.a * (-x.d) + x.b * (-x.c) - x.c * (-x.b) + x.d * x.a = 0; ring)

lemma conj_mul_self (x : Hurwitz) : x.conj * x = ofInt x.norm := by
  have h := mul_conj_self x.conj
  rwa [conj_conj, norm_conj] at h

lemma ofInt_mul (n : ℤ) (x : Hurwitz) :
    ofInt n * x = ⟨n * x.a, n * x.b, n * x.c, n * x.d,
      by have := x.par1; omega, by have := x.par2; omega, by have := x.par3; omega⟩ := ext_mul_two
  (by rw [two_mul_a]; change (2 * n) * x.a - 0 * x.b - 0 * x.c - 0 * x.d = 2 * (n * x.a); ring)
  (by rw [two_mul_b]; change (2 * n) * x.b + 0 * x.a + 0 * x.d - 0 * x.c = 2 * (n * x.b); ring)
  (by rw [two_mul_c]; change (2 * n) * x.c - 0 * x.d + 0 * x.a + 0 * x.b = 2 * (n * x.c); ring)
  (by rw [two_mul_d]; change (2 * n) * x.d + 0 * x.c - 0 * x.b + 0 * x.a = 2 * (n * x.d); ring)

lemma mul_ofInt (x : Hurwitz) (n : ℤ) : x * ofInt n = ofInt n * x := ext_mul_two
  (by rw [two_mul_a, ofInt_mul]; change x.a * (2 * n) - x.b * 0 - x.c * 0 - x.d * 0 = 2 * (n * x.a); ring)
  (by rw [two_mul_b, ofInt_mul]; change x.a * 0 + x.b * (2 * n) + x.c * 0 - x.d * 0 = 2 * (n * x.b); ring)
  (by rw [two_mul_c, ofInt_mul]; change x.a * 0 - x.b * 0 + x.c * (2 * n) + x.d * 0 = 2 * (n * x.c); ring)
  (by rw [two_mul_d, ofInt_mul]; change x.a * 0 + x.b * 0 - x.c * 0 + x.d * (2 * n) = 2 * (n * x.d); ring)

lemma ofInt_mul_ofInt (m n : ℤ) : ofInt m * ofInt n = ofInt (m * n) := by
  rw [ofInt_mul]
  exact ext (by change m * (2 * n) = 2 * (m * n); ring) (by simp [ofInt, lipschitz])
    (by simp [ofInt, lipschitz]) (by simp [ofInt, lipschitz])

lemma ofInt_add (m n : ℤ) : ofInt (m + n) = ofInt m + ofInt n :=
  ext (by change 2 * (m + n) = 2 * m + 2 * n; ring) rfl rfl rfl

lemma ofInt_sub (m n : ℤ) : ofInt (m - n) = ofInt m - ofInt n :=
  ext (by change 2 * (m - n) = 2 * m - 2 * n; ring) rfl rfl rfl

lemma ofInt_neg (n : ℤ) : ofInt (-n) = -ofInt n :=
  ext (by change 2 * (-n) = -(2 * n); ring) rfl rfl rfl

lemma ofInt_zero : ofInt 0 = 0 := rfl
lemma ofInt_one : ofInt 1 = 1 := rfl

lemma mul_left_cancel₀ {a x y : Hurwitz} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have h0 : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  have hn : a.norm * (x - y).norm = 0 := by rw [← norm_mul, h0, norm_zero]
  have ha0 : a.norm ≠ 0 := fun h' => ha ((norm_eq_zero_iff a).mp h')
  have hxy : (x - y).norm = 0 := (mul_eq_zero.mp hn).resolve_left ha0
  exact sub_eq_zero.mp ((norm_eq_zero_iff _).mp hxy)

lemma mul_right_cancel₀ {a x y : Hurwitz} (ha : a ≠ 0) (h : x * a = y * a) : x = y := by
  have h0 : (x - y) * a = 0 := by rw [sub_mul, h, sub_self]
  have hn : (x - y).norm * a.norm = 0 := by rw [← norm_mul, h0, norm_zero]
  have ha0 : a.norm ≠ 0 := fun h' => ha ((norm_eq_zero_iff a).mp h')
  have hxy : (x - y).norm = 0 := (mul_eq_zero.mp hn).resolve_right ha0
  exact sub_eq_zero.mp ((norm_eq_zero_iff _).mp hxy)

lemma ofInt_cancel {n : ℤ} (hn : n ≠ 0) {x y : Hurwitz} (h : ofInt n * x = ofInt n * y) : x = y := by
  refine mul_left_cancel₀ ?_ h
  intro h0
  have := congrArg Hurwitz.a h0
  change 2 * n = 0 at this
  omega

lemma iH_mul_iH : iH * iH = ofInt (-1) := ext_mul_two
  (by rw [two_mul_a]; rfl) (by rw [two_mul_b]; rfl) (by rw [two_mul_c]; rfl) (by rw [two_mul_d]; rfl)
lemma jH_mul_jH : jH * jH = ofInt (-1) := ext_mul_two
  (by rw [two_mul_a]; rfl) (by rw [two_mul_b]; rfl) (by rw [two_mul_c]; rfl) (by rw [two_mul_d]; rfl)
lemma kH_mul_kH : kH * kH = ofInt (-1) := ext_mul_two
  (by rw [two_mul_a]; rfl) (by rw [two_mul_b]; rfl) (by rw [two_mul_c]; rfl) (by rw [two_mul_d]; rfl)
lemma iH_mul_jH : iH * jH = kH := ext_mul_two
  (by rw [two_mul_a]; rfl) (by rw [two_mul_b]; rfl) (by rw [two_mul_c]; rfl) (by rw [two_mul_d]; rfl)
lemma jH_mul_iH : jH * iH = -kH := ext_mul_two
  (by rw [two_mul_a]; rfl) (by rw [two_mul_b]; rfl) (by rw [two_mul_c]; rfl) (by rw [two_mul_d]; rfl)
lemma conj_iH : iH.conj = -iH := ext rfl rfl rfl rfl

/-- Right-Euclidean division in the Hurwitz integers. -/
theorem exists_right_div (u v : Hurwitz) (hv : v ≠ 0) :
    ∃ q r : Hurwitz, u = q * v + r ∧ r.norm < v.norm := by
  have hvn : 0 < v.norm := Nat.pos_of_ne_zero (fun h => hv ((norm_eq_zero_iff v).mp h))
  set m : ℤ := v.norm
  have hm : 0 < m := Int.natCast_pos.mpr hvn
  set x := u * v.conj
  let rnd : ℤ → ℤ := fun t => 2 * ((t + m) / (2 * m))
  have hrnd : ∀ t : ℤ, -m ≤ t - m * rnd t ∧ t - m * rnd t < m := by
    intro t
    have h2m : 0 < 2 * m := by omega
    have h1 := Int.ediv_add_emod (t + m) (2 * m)
    have h2 := Int.emod_nonneg (t + m) (by omega : 2 * m ≠ 0)
    have h3 := Int.emod_lt_of_pos (t + m) h2m
    dsimp only [rnd]
    constructor <;> linarith
  let q0 : Hurwitz := ⟨rnd x.a, rnd x.b, rnd x.c, rnd x.d,
    by dsimp only [rnd]; omega, by dsimp only [rnd]; omega, by dsimp only [rnd]; omega⟩
  have hda := hrnd x.a; have hdb := hrnd x.b; have hdc := hrnd x.c; have hdd := hrnd x.d
  by_cases hall : x.a - m * q0.a = -m ∧ x.b - m * q0.b = -m ∧
      x.c - m * q0.c = -m ∧ x.d - m * q0.d = -m
  · let q1 : Hurwitz := ⟨q0.a - 1, q0.b - 1, q0.c - 1, q0.d - 1,
      by have := q0.par1; omega, by have := q0.par2; omega, by have := q0.par3; omega⟩
    have hx : x = q1 * ofInt m := by
      rw [mul_ofInt, ofInt_mul]
      exact ext (by change x.a = m * (q0.a - 1); linarith [hall.1])
        (by change x.b = m * (q0.b - 1); linarith [hall.2.1])
        (by change x.c = m * (q0.c - 1); linarith [hall.2.2.1])
        (by change x.d = m * (q0.d - 1); linarith [hall.2.2.2])
    have hu : u = q1 * v := by
      apply mul_right_cancel₀ (a := v.conj) (fun h => hv (by rw [← conj_conj v, h]; rfl))
      calc u * v.conj = x := rfl
        _ = q1 * ofInt m := hx
        _ = q1 * (v * v.conj) := by rw [mul_conj_self]
        _ = (q1 * v) * v.conj := (mul_assoc _ _ _).symm
    exact ⟨q1, 0, by rw [hu, add_zero], hvn⟩
  · refine ⟨q0, u - q0 * v, by abel, ?_⟩
    have hmul : (u - q0 * v) * v.conj = x - q0 * ofInt m := by
      rw [sub_mul, mul_assoc, mul_conj_self]
    have hsq : ∀ t : ℤ, -m ≤ t → t < m → t ^ 2 ≤ m ^ 2 := fun t h1 h2 => by nlinarith
    have hsq_lt : ∀ t : ℤ, -m ≤ t → t < m → t ≠ -m → t ^ 2 < m ^ 2 := fun t h1 h2 h3 => by nlinarith
    have hsum_lt : (x.a - m * q0.a) ^ 2 + (x.b - m * q0.b) ^ 2 +
        (x.c - m * q0.c) ^ 2 + (x.d - m * q0.d) ^ 2 < 4 * m ^ 2 := by
      have ha1 := hsq _ hda.1 hda.2; have hb1 := hsq _ hdb.1 hdb.2
      have hc1 := hsq _ hdc.1 hdc.2; have hd1 := hsq _ hdd.1 hdd.2
      by_cases h1 : x.a - m * q0.a = -m
      · by_cases h2 : x.b - m * q0.b = -m
        · by_cases h3 : x.c - m * q0.c = -m
          · have h4 : x.d - m * q0.d ≠ -m := fun h4 => hall ⟨h1, h2, h3, h4⟩
            have := hsq_lt _ hdd.1 hdd.2 h4; linarith
          · have := hsq_lt _ hdc.1 hdc.2 h3; linarith
        · have := hsq_lt _ hdb.1 hdb.2 h2; linarith
      · have := hsq_lt _ hda.1 hda.2 h1; linarith
    have hnorm : ((x - q0 * ofInt m).norm : ℤ) < m ^ 2 := by
      have h4 := four_mul_norm (x - q0 * ofInt m)
      have hq : q0 * ofInt m = ⟨m * q0.a, m * q0.b, m * q0.c, m * q0.d,
        by have := q0.par1; omega, by have := q0.par2; omega, by have := q0.par3; omega⟩ := by
        rw [mul_ofInt, ofInt_mul]
      have ha' : (x - q0 * ofInt m).a = x.a - m * q0.a := by rw [hq]; rfl
      have hb' : (x - q0 * ofInt m).b = x.b - m * q0.b := by rw [hq]; rfl
      have hc' : (x - q0 * ofInt m).c = x.c - m * q0.c := by rw [hq]; rfl
      have hd' : (x - q0 * ofInt m).d = x.d - m * q0.d := by rw [hq]; rfl
      rw [ha', hb', hc', hd'] at h4
      linarith
    have hprod : ((u - q0 * v).norm : ℤ) * m < m * m := by
      have : ((u - q0 * v).norm : ℤ) * m = ((x - q0 * ofInt m).norm : ℤ) := by
        rw [← hmul, norm_mul, norm_conj]; push_cast; rfl
      linarith
    have : ((u - q0 * v).norm : ℤ) < m := by nlinarith
    exact Int.ofNat_lt.mp this

/-- Right-gcd in `Hurwitz`: `H*u + H*v = H*g`. -/
theorem exists_rgcd (u v : Hurwitz) :
    ∃ g r1 r2 s1 s2 : Hurwitz, g = r1 * u + r2 * v ∧ u = s1 * g ∧ v = s2 * g := by
  induction hn : v.norm using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases hv : v = 0
    · exact ⟨u, 1, 0, 1, 0, by simp [hv], by simp, by simp [hv]⟩
    · obtain ⟨q, r, hqr, hlt⟩ := exists_right_div u v hv
      rw [hn] at hlt
      obtain ⟨g, r1, r2, s1, s2, hg, hv_eq, hr_eq⟩ := ih r.norm hlt v r rfl
      refine ⟨g, r2, r1 - r2 * q, q * s1 + s2, s1, ?_, ?_, hv_eq⟩
      · have hr : r = u - q * v := eq_sub_of_add_eq' hqr.symm
        rw [hg, hr]; noncomm_ring
      · rw [hqr, hv_eq, hr_eq]; noncomm_ring

/-- Left-gcd in `Hurwitz`: `u*H + v*H = g*H`. -/
theorem exists_lgcd (u v : Hurwitz) :
    ∃ g r1 r2 s1 s2 : Hurwitz, g = u * r1 + v * r2 ∧ u = g * s1 ∧ v = g * s2 := by
  obtain ⟨g, r1, r2, s1, s2, hg, hu, hv⟩ := exists_rgcd u.conj v.conj
  refine ⟨g.conj, r1.conj, r2.conj, s1.conj, s2.conj, ?_, ?_, ?_⟩
  · rw [hg, conj_add, conj_mul, conj_mul, conj_conj, conj_conj]
  · have := congrArg conj hu; rwa [conj_conj, conj_mul] at this
  · have := congrArg conj hv; rwa [conj_conj, conj_mul] at this

/-- All 24 Hurwitz units via an explicit bijection from `Fin 24`. -/
def unitCoords : Fin 24 → ℤ × ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (2, 0, 0, 0)
  | ⟨1, _⟩ => (-2, 0, 0, 0)
  | ⟨2, _⟩ => (0, 2, 0, 0)
  | ⟨3, _⟩ => (0, -2, 0, 0)
  | ⟨4, _⟩ => (0, 0, 2, 0)
  | ⟨5, _⟩ => (0, 0, -2, 0)
  | ⟨6, _⟩ => (0, 0, 0, 2)
  | ⟨7, _⟩ => (0, 0, 0, -2)
  | ⟨8, _⟩ => (1, 1, 1, 1)
  | ⟨9, _⟩ => (1, 1, 1, -1)
  | ⟨10, _⟩ => (1, 1, -1, 1)
  | ⟨11, _⟩ => (1, 1, -1, -1)
  | ⟨12, _⟩ => (1, -1, 1, 1)
  | ⟨13, _⟩ => (1, -1, 1, -1)
  | ⟨14, _⟩ => (1, -1, -1, 1)
  | ⟨15, _⟩ => (1, -1, -1, -1)
  | ⟨16, _⟩ => (-1, 1, 1, 1)
  | ⟨17, _⟩ => (-1, 1, 1, -1)
  | ⟨18, _⟩ => (-1, 1, -1, 1)
  | ⟨19, _⟩ => (-1, 1, -1, -1)
  | ⟨20, _⟩ => (-1, -1, 1, 1)
  | ⟨21, _⟩ => (-1, -1, 1, -1)
  | ⟨22, _⟩ => (-1, -1, -1, 1)
  | ⟨23, _⟩ => (-1, -1, -1, -1)

private lemma unitCoords_par (i : Fin 24) :
    (unitCoords i).1 % 2 = (unitCoords i).2.1 % 2 ∧
    (unitCoords i).2.1 % 2 = (unitCoords i).2.2.1 % 2 ∧
    (unitCoords i).2.2.1 % 2 = (unitCoords i).2.2.2 % 2 := by
  fin_cases i <;> decide

private lemma unitCoords_sq (i : Fin 24) :
    (unitCoords i).1 ^ 2 + (unitCoords i).2.1 ^ 2 +
      (unitCoords i).2.2.1 ^ 2 + (unitCoords i).2.2.2 ^ 2 = 4 := by
  fin_cases i <;> decide

private def finOfUnitCoords : ℤ × ℤ × ℤ × ℤ → Fin 24
  | (2, 0, 0, 0) => ⟨0, by omega⟩
  | (-2, 0, 0, 0) => ⟨1, by omega⟩
  | (0, 2, 0, 0) => ⟨2, by omega⟩
  | (0, -2, 0, 0) => ⟨3, by omega⟩
  | (0, 0, 2, 0) => ⟨4, by omega⟩
  | (0, 0, -2, 0) => ⟨5, by omega⟩
  | (0, 0, 0, 2) => ⟨6, by omega⟩
  | (0, 0, 0, -2) => ⟨7, by omega⟩
  | (1, 1, 1, 1) => ⟨8, by omega⟩
  | (1, 1, 1, -1) => ⟨9, by omega⟩
  | (1, 1, -1, 1) => ⟨10, by omega⟩
  | (1, 1, -1, -1) => ⟨11, by omega⟩
  | (1, -1, 1, 1) => ⟨12, by omega⟩
  | (1, -1, 1, -1) => ⟨13, by omega⟩
  | (1, -1, -1, 1) => ⟨14, by omega⟩
  | (1, -1, -1, -1) => ⟨15, by omega⟩
  | (-1, 1, 1, 1) => ⟨16, by omega⟩
  | (-1, 1, 1, -1) => ⟨17, by omega⟩
  | (-1, 1, -1, 1) => ⟨18, by omega⟩
  | (-1, 1, -1, -1) => ⟨19, by omega⟩
  | (-1, -1, 1, 1) => ⟨20, by omega⟩
  | (-1, -1, 1, -1) => ⟨21, by omega⟩
  | (-1, -1, -1, 1) => ⟨22, by omega⟩
  | (-1, -1, -1, -1) => ⟨23, by omega⟩
  | _ => ⟨0, by omega⟩

private lemma unitCoords_inj : Function.Injective unitCoords := by
  have hinv : ∀ i : Fin 24, finOfUnitCoords (unitCoords i) = i := by
    intro i; fin_cases i <;> rfl
  intro i j h
  rw [← hinv i, ← hinv j, h]

def unitOfFin (i : Fin 24) : Hurwitz :=
  ⟨(unitCoords i).1, (unitCoords i).2.1, (unitCoords i).2.2.1, (unitCoords i).2.2.2,
    (unitCoords_par i).1, (unitCoords_par i).2.1, (unitCoords_par i).2.2⟩

lemma unitOfFin_inj : Function.Injective unitOfFin := by
  intro i j h
  apply unitCoords_inj
  have ha := congrArg Hurwitz.a h
  have hb := congrArg Hurwitz.b h
  have hc := congrArg Hurwitz.c h
  have hd := congrArg Hurwitz.d h
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

def units24 : Finset Hurwitz := Finset.univ.image unitOfFin

lemma units24_card : units24.card = 24 := by
  rw [units24, Finset.card_image_of_injective _ unitOfFin_inj, Finset.card_fin]

lemma mem_units24_iff (x : Hurwitz) : x ∈ units24 ↔ x.norm = 1 := by
  have hsq0 : ∀ t : ℤ, t ^ 2 ≤ 0 → t = 0 := fun t ht =>
    sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg t))
  have hsq1 : ∀ t : ℤ, t ^ 2 ≤ 1 → t = -1 ∨ t = 0 ∨ t = 1 := fun t ht => by
    have h1 : -1 ≤ t := by nlinarith [sq_nonneg (t + 1)]
    have h2 : t ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
    omega
  have hsq4 : ∀ t : ℤ, t ^ 2 ≤ 4 → -2 ≤ t ∧ t ≤ 2 := fun t ht =>
    ⟨by nlinarith [sq_nonneg (t + 2)], by nlinarith [sq_nonneg (t - 2)]⟩
  constructor
  · intro hx
    rw [units24, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    have h4 := four_mul_norm (unitOfFin i)
    have hsq := unitCoords_sq i
    change 4 * ((unitOfFin i).norm : ℤ) = _ at h4
    dsimp [unitOfFin] at h4
    omega
  · intro h
    rw [units24, Finset.mem_image]
    have h4 := four_mul_norm x
    rw [h] at h4
    have hp1 := x.par1; have hp2 := x.par2; have hp3 := x.par3
    have hmk : ∀ i : Fin 24, x.a = (unitCoords i).1 → x.b = (unitCoords i).2.1 →
        x.c = (unitCoords i).2.2.1 → x.d = (unitCoords i).2.2.2 →
        ∃ j ∈ Finset.univ, unitOfFin j = x :=
      fun i ha hb hc hd => ⟨i, Finset.mem_univ i, ext ha.symm hb.symm hc.symm hd.symm⟩
    have hmod : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have ha : x.a = 2 * (x.a / 2) := by omega
      have hb : x.b = 2 * (x.b / 2) := by omega
      have hc : x.c = 2 * (x.c / 2) := by omega
      have hd : x.d = 2 * (x.d / 2) := by omega
      set A := x.a / 2; set B := x.b / 2; set C := x.c / 2; set D := x.d / 2
      have hsq : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = 1 := by rw [ha, hb, hc, hd] at h4; linarith
      have nA := sq_nonneg A; have nB := sq_nonneg B; have nC := sq_nonneg C; have nD := sq_nonneg D
      have hA := hsq1 A (by linarith)
      rcases hA with hA | hA | hA
      · have hB := hsq0 B (by rw [hA] at hsq; linarith)
        have hC := hsq0 C (by rw [hA] at hsq; linarith)
        have hD := hsq0 D (by rw [hA] at hsq; linarith)
        exact hmk ⟨1, by omega⟩ (by omega) (by omega) (by omega) (by omega)
      · have hB := hsq1 B (by linarith)
        rcases hB with hB | hB | hB
        · have hC := hsq0 C (by rw [hA, hB] at hsq; linarith)
          have hD := hsq0 D (by rw [hA, hB] at hsq; linarith)
          exact hmk ⟨3, by omega⟩ (by omega) (by omega) (by omega) (by omega)
        · have hC := hsq1 C (by linarith)
          rcases hC with hC | hC | hC
          · have hD := hsq0 D (by rw [hA, hB, hC] at hsq; linarith)
            exact hmk ⟨5, by omega⟩ (by omega) (by omega) (by omega) (by omega)
          · have hD : D = -1 ∨ D = 1 := by
              have h1 := hsq1 D (by linarith)
              have hne : D ≠ 0 := fun h0' => by rw [hA, hB, hC, h0'] at hsq; norm_num at hsq
              omega
            rcases hD with hD | hD
            · exact hmk ⟨7, by omega⟩ (by omega) (by omega) (by omega) (by omega)
            · exact hmk ⟨6, by omega⟩ (by omega) (by omega) (by omega) (by omega)
          · have hD := hsq0 D (by rw [hA, hB, hC] at hsq; linarith)
            exact hmk ⟨4, by omega⟩ (by omega) (by omega) (by omega) (by omega)
        · have hC := hsq0 C (by rw [hA, hB] at hsq; linarith)
          have hD := hsq0 D (by rw [hA, hB] at hsq; linarith)
          exact hmk ⟨2, by omega⟩ (by omega) (by omega) (by omega) (by omega)
      · have hB := hsq0 B (by rw [hA] at hsq; linarith)
        have hC := hsq0 C (by rw [hA] at hsq; linarith)
        have hD := hsq0 D (by rw [hA] at hsq; linarith)
        exact hmk ⟨0, by omega⟩ (by omega) (by omega) (by omega) (by omega)
    · have na := sq_nonneg x.a; have nb := sq_nonneg x.b; have nc := sq_nonneg x.c; have nd := sq_nonneg x.d
      have ha : x.a = 1 ∨ x.a = -1 := by have := hsq4 x.a (by linarith); omega
      have hb : x.b = 1 ∨ x.b = -1 := by have := hsq4 x.b (by linarith); omega
      have hc : x.c = 1 ∨ x.c = -1 := by have := hsq4 x.c (by linarith); omega
      have hd : x.d = 1 ∨ x.d = -1 := by have := hsq4 x.d (by linarith); omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rcases hc with hc | hc <;> rcases hd with hd | hd
      · exact hmk ⟨8, by omega⟩ ha hb hc hd
      · exact hmk ⟨9, by omega⟩ ha hb hc hd
      · exact hmk ⟨10, by omega⟩ ha hb hc hd
      · exact hmk ⟨11, by omega⟩ ha hb hc hd
      · exact hmk ⟨12, by omega⟩ ha hb hc hd
      · exact hmk ⟨13, by omega⟩ ha hb hc hd
      · exact hmk ⟨14, by omega⟩ ha hb hc hd
      · exact hmk ⟨15, by omega⟩ ha hb hc hd
      · exact hmk ⟨16, by omega⟩ ha hb hc hd
      · exact hmk ⟨17, by omega⟩ ha hb hc hd
      · exact hmk ⟨18, by omega⟩ ha hb hc hd
      · exact hmk ⟨19, by omega⟩ ha hb hc hd
      · exact hmk ⟨20, by omega⟩ ha hb hc hd
      · exact hmk ⟨21, by omega⟩ ha hb hc hd
      · exact hmk ⟨22, by omega⟩ ha hb hc hd
      · exact hmk ⟨23, by omega⟩ ha hb hc hd

/-!
## Part 2: Left Ideal Index, Hopf Map, and Exact Hurwitz Theorem `|T(d)| = 6 * |S(d)|`
-/

def leftIdeal (w : Hurwitz) : AddSubgroup Hurwitz where
  carrier := {y | ∃ x : Hurwitz, y = x * w}
  add_mem' := by rintro _ _ ⟨x1, rfl⟩ ⟨x2, rfl⟩; exact ⟨x1 + x2, (add_mul _ _ _).symm⟩
  zero_mem' := ⟨0, (zero_mul w).symm⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, (neg_mul x w).symm⟩

def mulRightHom (w : Hurwitz) : Hurwitz →+ Hurwitz where
  toFun := fun x => x * w
  map_zero' := zero_mul w
  map_add' := fun x y => add_mul x y w

lemma range_mulRightHom (w : Hurwitz) : (mulRightHom w).range = leftIdeal w := by
  ext y; simp [mulRightHom, leftIdeal, eq_comm]

lemma leftIdeal_mul_le (w1 w2 : Hurwitz) : leftIdeal (w1 * w2) ≤ leftIdeal w2 := by
  rintro _ ⟨x, rfl⟩; exact ⟨x * w1, mul_assoc x w1 w2⟩

lemma leftIdeal_index_mul (w1 w2 : Hurwitz) (hw2 : w2 ≠ 0) :
    (leftIdeal (w1 * w2)).index = (leftIdeal w1).index * (leftIdeal w2).index := by
  have hcomap : (leftIdeal (w1 * w2)).comap (mulRightHom w2) = leftIdeal w1 := by
    ext x
    simp only [AddSubgroup.mem_comap, mulRightHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, leftIdeal,
      AddSubgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, mul_right_cancel₀ hw2 (by rw [hy, mul_assoc])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, (mul_assoc y w1 w2).symm⟩
  have hrel := AddSubgroup.relIndex_mul_index (leftIdeal_mul_le w1 w2)
  rw [← hrel, ← range_mulRightHom w2, ← AddSubgroup.index_comap, hcomap]

def toCoord : Hurwitz ≃+ (ℤ × ℤ × ℤ × ℤ) where
  toFun x := ((x.a - x.d) / 2, (x.b - x.d) / 2, (x.c - x.d) / 2, x.d)
  invFun p := ⟨2 * p.1 + p.2.2.2, 2 * p.2.1 + p.2.2.2, 2 * p.2.2.1 + p.2.2.2, p.2.2.2,
    by omega, by omega, by omega⟩
  left_inv x := by
    have h1 := x.par1; have h2 := x.par2; have h3 := x.par3
    exact ext (by omega) (by omega) (by omega) rfl
  right_inv p := by
    rcases p with ⟨c0, c1, c2, c3⟩
    ext <;> dsimp <;> omega
  map_add' x y := by
    have hx1 := x.par1; have hx2 := x.par2; have hx3 := x.par3
    have hy1 := y.par1; have hy2 := y.par2; have hy3 := y.par3
    ext <;> dsimp <;> change _ = _ <;> omega

lemma mem_leftIdeal_ofInt_iff (m : ℕ) (x : Hurwitz) :
    x ∈ leftIdeal (ofInt m) ↔
      ((m : ℤ) ∣ (toCoord x).1 ∧ (m : ℤ) ∣ (toCoord x).2.1 ∧
       (m : ℤ) ∣ (toCoord x).2.2.1 ∧ (m : ℤ) ∣ (toCoord x).2.2.2) := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_ofInt, ofInt_mul]
    have hy1 := y.par1; have hy2 := y.par2; have hy3 := y.par3
    refine ⟨⟨(y.a - y.d) / 2, ?_⟩, ⟨(y.b - y.d) / 2, ?_⟩, ⟨(y.c - y.d) / 2, ?_⟩, ⟨y.d, rfl⟩⟩
    · dsimp [toCoord]; omega
    · dsimp [toCoord]; omega
    · dsimp [toCoord]; omega
  · rintro ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩⟩
    refine ⟨toCoord.symm (k0, k1, k2, k3), ?_⟩
    rw [mul_ofInt, ofInt_mul]
    have hx := toCoord.symm_apply_apply x
    rw [← hx]
    apply ext <;> dsimp [toCoord] at hk0 hk1 hk2 hk3 ⊢ <;> linarith

lemma leftIdeal_index_ofInt (d : ℕ) (hd : 0 < d) :
    (leftIdeal (ofInt d)).index = d ^ 4 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  let φ : Hurwitz →+ (ZMod d × ZMod d × ZMod d × ZMod d) :=
    { toFun := fun x => ((toCoord x).1, (toCoord x).2.1, (toCoord x).2.2.1, (toCoord x).2.2.2)
      map_zero' := by simp [map_zero]
      map_add' := fun x y => by simp [map_add] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨z0, z1, z2, z3⟩
    refine ⟨toCoord.symm (z0.val, z1.val, z2.val, z3.val), ?_⟩
    simp [φ, toCoord.apply_symm_apply]
  have hker : φ.ker = leftIdeal (ofInt d) := by
    ext x
    rw [AddMonoidHom.mem_ker, mem_leftIdeal_ofInt_iff]
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have heq : (Hurwitz ⧸ leftIdeal (ofInt d)) ≃+ (ZMod d × ZMod d × ZMod d × ZMod d) := by
    rw [← hker]
    exact QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  rw [AddSubgroup.index, Nat.card_congr heq.toEquiv]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  ring

lemma leftIdeal_index_prime (w : Hurwitz) (hp : Nat.Prime w.norm) (hodd : Odd w.norm) :
    (leftIdeal w).index = w.norm ^ 2 := by
  set p := w.norm
  have hw0 : w ≠ 0 := fun h => by subst h; exact hp.ne_zero rfl
  have hwc0 : w.conj ≠ 0 := fun h => hw0 (by rw [← conj_conj w, h]; rfl)
  have hprod : (leftIdeal w).index * (leftIdeal w.conj).index = p ^ 4 := by
    rw [← leftIdeal_index_mul w w.conj hwc0, mul_conj_self]
    exact leftIdeal_index_ofInt p hp.pos
  have hnot_one : ∀ u : Hurwitz, u.norm = p → (leftIdeal u).index ≠ 1 := by
    intro u hu h1
    have htop : leftIdeal u = ⊤ := (AddSubgroup.index_eq_one).mp h1
    have hmem : (1 : Hurwitz) ∈ leftIdeal u := htop ▸ trivial
    rcases hmem with ⟨x, hx⟩
    have hn : (1 : ℕ) = x.norm * p := by
      rw [← norm_one, hx, norm_mul, hu]
    have : p ∣ 1 := ⟨x.norm, by linarith⟩
    exact hp.not_dvd_one this
  have hnot_p : ∀ u : Hurwitz, u.norm = p → (leftIdeal u).index ≠ p := by
    intro u hu hidx
    have hcard : Nat.card (Hurwitz ⧸ leftIdeal u) = p := hidx
    haveI : Finite (Hurwitz ⧸ leftIdeal u) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
    have h1_not : (1 : Hurwitz) ∉ leftIdeal u := by
      rintro ⟨x, hx⟩
      have : (1 : ℕ) = x.norm * p := by rw [← norm_one, hx, norm_mul, hu]
      exact hp.not_dvd_one ⟨x.norm, by linarith⟩
    have hp_mem : ofInt p ∈ leftIdeal u := ⟨u.conj, by rw [conj_mul_self, hu]⟩
    -- Every element of `Hurwitz ⧸ leftIdeal u` is `k • (1 : Hurwitz ⧸ leftIdeal u)` since `p` is prime
    have hq1_ne : (1 : Hurwitz) +ᵥ (0 : Hurwitz ⧸ leftIdeal u) ≠ 0 := by
      simpa [QuotientAddGroup.eq_zero_iff] using h1_not
    have hgen : ∀ y : Hurwitz, ∃ c : ℤ, y - ofInt c ∈ leftIdeal u := by
      intro y
      let q1 : Hurwitz ⧸ leftIdeal u := QuotientAddGroup.mk 1
      have hq1_ne0 : q1 ≠ 0 := by
        intro h0
        exact h1_not ((QuotientAddGroup.eq_zero_iff 1).mp h0)
      let H := AddSubgroup.zmultiples q1
      have hH_dvd : Nat.card H ∣ p := by
        rw [← hcard]
        exact AddSubgroup.card_subgroup_dvd_card H
      have hH_ne1 : Nat.card H ≠ 1 := by
        intro h1
        haveI := Fintype.ofFinite H
        have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hq1_mem : q1 ∈ H := AddSubgroup.mem_zmultiples q1
        have : (⟨q1, hq1_mem⟩ : H) = 0 := Subsingleton.elim _ _
        exact hq1_ne0 (congrArg Subtype.val this)
      have hH_eq : Nat.card H = p := (hp.eq_one_or_self_of_dvd _ hH_dvd).resolve_left hH_ne1
      have hH_top : H = ⊤ := by
        apply AddSubgroup.eq_top_of_card_eq
        rw [hH_eq, hcard]
      have hy_mem : QuotientAddGroup.mk y ∈ H := hH_top ▸ trivial
      rcases AddSubgroup.mem_zmultiples_iff.mp hy_mem with ⟨c, hc⟩
      have hzsmul : ∀ n : ℤ, n • (1 : Hurwitz) = ofInt n := by
        intro n
        have : n • (1 : Hurwitz) = ofInt n * 1 := by
          induction n using Int.induction_on with
          | zero => simp [ofInt_zero]
          | succ k ih =>
            rw [add_zsmul, one_zsmul, ih, mul_one, ofInt_add, ofInt_one, mul_one]
          | pred k ih =>
            rw [sub_zsmul, one_zsmul, ih, mul_one, ofInt_sub, ofInt_one, mul_one]
        rwa [mul_one] at this
      have hmk : QuotientAddGroup.mk (ofInt c) = QuotientAddGroup.mk y := by
        rw [← hc, ← map_zsmul, hzsmul]
      exact ⟨c, (QuotientAddGroup.eq).mp hmk.symm |> fun h => by
        simpa [sub_eq_add_neg, add_comm] using (leftIdeal u).neg_mem h⟩
    obtain ⟨c1, hc1⟩ := hgen iH
    obtain ⟨c2, hc2⟩ := hgen jH
    obtain ⟨c3, hc3⟩ := hgen kH
    have hmul_left : ∀ (a z : Hurwitz), z ∈ leftIdeal u → a * z ∈ leftIdeal u := by
      rintro a _ ⟨x, rfl⟩; exact ⟨a * x, mul_assoc a x u⟩
    have hA : kH - ofInt (c2 * c1) ∈ leftIdeal u := by
      have h1 := hmul_left iH _ hc2
      have h2 := hmul_left (ofInt c2) _ hc1
      have hsum := (leftIdeal u).add_mem h1 h2
      have heq : iH * (jH - ofInt c2) + ofInt c2 * (iH - ofInt c1) = kH - ofInt (c2 * c1) := by
        rw [mul_sub, mul_sub, iH_mul_jH, mul_ofInt, ofInt_mul_ofInt]
        abel
      rwa [heq] at hsum
    have hB : -kH - ofInt (c1 * c2) ∈ leftIdeal u := by
      have h1 := hmul_left jH _ hc1
      have h2 := hmul_left (ofInt c1) _ hc2
      have hsum := (leftIdeal u).add_mem h1 h2
      have heq : jH * (iH - ofInt c1) + ofInt c1 * (jH - ofInt c2) = -kH - ofInt (c1 * c2) := by
        rw [mul_sub, mul_sub, jH_mul_iH, mul_ofInt, ofInt_mul_ofInt]
        abel
      rwa [heq] at hsum
    have h2c3 : ofInt (2 * c3) ∈ leftIdeal u := by
      have h1 := (leftIdeal u).sub_mem hA hc3
      have h2 := (leftIdeal u).add_mem hB hc3
      have h3 := (leftIdeal u).sub_mem h2 h1
      have heq : (-kH - ofInt (c1 * c2) + (kH - ofInt c3)) -
          (kH - ofInt (c2 * c1) - (kH - ofInt c3)) = -ofInt (2 * c3) := by
        have : ofInt (c1 * c2) = ofInt (c2 * c1) := by rw [mul_comm]
        rw [this, show (2 * c3 : ℤ) = c3 + c3 by ring, ofInt_add]
        abel
      rw [heq] at h3
      simpa using (leftIdeal u).neg_mem h3
    have hdvd_int : ∀ m : ℤ, ofInt m ∈ leftIdeal u → (p : ℤ) ∣ m := by
      intro m ⟨x, hx⟩
      have hn : m.natAbs ^ 2 = x.norm * p := by
        rw [← norm_ofInt m, hx, norm_mul, hu]
      have hp_dvd : p ∣ m.natAbs ^ 2 := ⟨x.norm, by linarith⟩
      have hp_dvd' : p ∣ m.natAbs := hp.dvd_of_dvd_pow hp_dvd
      exact Int.natCast_dvd.mpr hp_dvd'
    have hp_dvd_2c3 : (p : ℤ) ∣ 2 * c3 := hdvd_int (2 * c3) h2c3
    have hp_not_dvd_2 : ¬ ((p : ℤ) ∣ 2) := by
      intro h2
      have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
      rcases hodd with ⟨k, hk⟩
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have hp_dvd_c3 : (p : ℤ) ∣ c3 := by
      have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hprime_int.dvd_or_dvd hp_dvd_2c3).resolve_left hp_not_dvd_2
    rcases hp_dvd_c3 with ⟨t, ht⟩
    have hc3_mem : ofInt c3 ∈ leftIdeal u := by
      rw [ht, ← ofInt_mul_ofInt, mul_comm]
      exact hmul_left (ofInt t) _ hp_mem
    have hk_mem : kH ∈ leftIdeal u := by
      have := (leftIdeal u).add_mem hc3 hc3_mem
      simpa using this
    have h1_mem : (1 : Hurwitz) ∈ leftIdeal u := by
      have := hmul_left (-kH) _ hk_mem
      have hk1 : -kH * kH = 1 := by
        rw [neg_mul, kH_mul_kH, ← ofInt_neg, neg_neg, ofInt_one]
      rwa [hk1] at this
    exact h1_not h1_mem
  have hdvd : (leftIdeal w).index ∣ p ^ 4 := ⟨(leftIdeal w.conj).index, hprod.symm⟩
  obtain ⟨k, hk4, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_ne0 : k ≠ 0 := fun h => hnot_one w rfl (by rw [hk, h, pow_zero])
  have hk_ne1 : k ≠ 1 := fun h => hnot_p w rfl (by rw [hk, h, pow_one])
  have hk_ne3 : k ≠ 3 := by
    intro h
    rw [hk, h] at hprod
    have hcw : (leftIdeal w.conj).index = p := by
      have : p ^ 3 * (leftIdeal w.conj).index = p ^ 3 * p := by linarith
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) this
    exact hnot_p w.conj (norm_conj w) hcw
  have hk_ne4 : k ≠ 4 := by
    intro h
    rw [hk, h] at hprod
    have hcw : (leftIdeal w.conj).index = 1 := by
      have : p ^ 4 * (leftIdeal w.conj).index = p ^ 4 * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 4) this
    exact hnot_one w.conj (norm_conj w) hcw
  have hk2 : k = 2 := by omega
  rw [hk, hk2]

lemma leftIdeal_index_eq_norm_sq (w : Hurwitz) (hodd : Odd w.norm) :
    (leftIdeal w).index = w.norm ^ 2 := by
  induction hn : w.norm using Nat.strong_induction_on generalizing w with
  | h d ih =>
    by_cases hd1 : d = 1
    · have hw1 : w.norm = 1 := hn.trans hd1
      have htop : leftIdeal w = ⊤ := by
        rw [eq_top_iff]
        intro x _
        refine ⟨x * w.conj, ?_⟩
        rw [mul_assoc, conj_mul_self, hw1, Nat.cast_one, ofInt_one, mul_one]
      rw [htop, AddSubgroup.index_top, hd1, one_pow]
    · have hd_gt1 : 1 < d := by rcases hodd with ⟨k, hk⟩; omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hp_odd : Odd p := hodd.of_dvd_nat (hn ▸ hpd)
      obtain ⟨g, r1, r2, s1, s2, hg, hw_eq, hp_eq⟩ := exists_rgcd w (ofInt p)
      have hg_dvd_p2 : g.norm ∣ p ^ 2 := by
        have := congrArg norm hp_eq
        rw [norm_ofInt, Int.natAbs_natCast, norm_mul] at this
        exact ⟨s2.norm, by linarith⟩
      have hg_ne0 : g ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hp_eq
        have := congrArg norm hp_eq
        rw [norm_ofInt, Int.natAbs_natCast, norm_zero] at this
        exact hp.ne_zero (pow_eq_zero this)
      -- Show p ∣ g.norm using g = r1 * w + r2 * p
      have hp_dvd_gn : p ∣ g.norm := by
        have hsum : g * g.conj = r1 * (w * w.conj) * r1.conj +
            ofInt p * (r1 * w * r2.conj + r2 * w.conj * r1.conj) +
            ofInt (p * p) * (r2 * r2.conj) := by
          rw [hg, conj_add, conj_mul, conj_mul, conj_ofInt]
          calc (r1 * w + r2 * ofInt p) * (w.conj * r1.conj + ofInt p * r2.conj)
              = r1 * w * w.conj * r1.conj + r1 * w * ofInt p * r2.conj +
                r2 * ofInt p * w.conj * r1.conj + r2 * ofInt p * ofInt p * r2.conj := by noncomm_ring
            _ = r1 * (w * w.conj) * r1.conj +
                ofInt p * (r1 * w * r2.conj + r2 * w.conj * r1.conj) +
                ofInt (p * p) * (r2 * r2.conj) := by
                have hc1 : r1 * w * ofInt p * r2.conj = ofInt p * (r1 * w * r2.conj) := by
                  rw [mul_ofInt, mul_assoc]
                have hc2 : r2 * ofInt p * w.conj * r1.conj = ofInt p * (r2 * w.conj * r1.conj) := by
                  rw [mul_ofInt r2, mul_assoc, mul_assoc]
                have hc3 : r2 * ofInt p * ofInt p * r2.conj = ofInt (p * p) * (r2 * r2.conj) := by
                  rw [mul_ofInt r2, mul_assoc, mul_ofInt, ← mul_assoc (ofInt p), ofInt_mul_ofInt, mul_assoc]
                rw [hc1, hc2, hc3, mul_add]
                noncomm_ring
        rw [mul_conj_self, mul_conj_self, mul_conj_self, mul_conj_self, hn] at hsum
        have hterm1 : r1 * ofInt d * r1.conj = ofInt (d * r1.norm) := by
          rw [mul_ofInt, mul_assoc, mul_conj_self, ofInt_mul_ofInt]
        rw [hterm1] at hsum
        have ha := congrArg Hurwitz.a hsum
        simp only [Add.add, ofInt_mul] at ha
        change 2 * (g.norm : ℤ) = 2 * ((d : ℤ) * (r1.norm : ℤ)) +
          (p : ℤ) * (r1 * w * r2.conj + r2 * w.conj * r1.conj).a +
          ((p : ℤ) * (p : ℤ)) * (2 * (r2.norm : ℤ)) at ha
        have hpdz : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
        have h2p : (p : ℤ) ∣ 2 * (g.norm : ℤ) := by
          rcases hpdz with ⟨q, hq⟩
          refine ⟨2 * q * r1.norm + (r1 * w * r2.conj + r2 * w.conj * r1.conj).a +
            2 * p * r2.norm, ?_⟩
          rw [hq] at ha; linarith
        have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hp_not_dvd_2 : ¬ ((p : ℤ) ∣ 2) := by
          intro h2
          have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
          rcases hp_odd with ⟨k, hk⟩
          have := Nat.le_of_dvd (by norm_num) this; omega
        exact Int.natCast_dvd_natCast.mp ((hprime_int.dvd_or_dvd h2p).resolve_left hp_not_dvd_2)
      obtain ⟨k, hk2, hgk⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd_p2
      have hk_ne0 : k ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hgk
        exact hp.not_dvd_one (hgk ▸ hp_dvd_gn)
      have hgn_eq : g.norm = p ∨ g.norm = p ^ 2 := by
        have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl
        · left; simpa using hgk
        · right; exact hgk
      have hs1_norm : s1.norm * g.norm = d := by
        rw [← norm_mul, ← hw_eq, hn]
      have hs1_odd : Odd s1.norm := hodd.of_dvd_nat ⟨g.norm, hs1_norm.symm⟩
      have hs1_lt : s1.norm < d := by
        have hg_gt1 : 1 < g.norm := by
          rcases hgn_eq with h1 | h2
          · exact h1 ▸ hp.one_lt
          · rw [h2]; nlinarith [hp.one_lt]
        have hs1_pos : 0 < s1.norm := by
          rcases Nat.eq_zero_or_pos s1.norm with h0 | hpos
          · rw [h0, zero_mul] at hs1_norm; omega
          · exact hpos
        nlinarith
      rw [hw_eq, leftIdeal_index_mul s1 g hg_ne0, ih s1.norm hs1_lt s1 hs1_odd rfl]
      rcases hgn_eq with hgn_p | hgn_p2
      · rw [leftIdeal_index_prime g (hgn_p ▸ hp) (hgn_p ▸ hp_odd), hgn_p, ← mul_pow,
          ← hgn_p, hs1_norm]
      · -- g.norm = p^2 and ofInt p = s2 * g => s2.norm = 1 => leftIdeal g = leftIdeal (ofInt p)
        have hs2_norm : s2.norm = 1 := by
          have := congrArg norm hp_eq
          rw [norm_ofInt, Int.natAbs_natCast, norm_mul, hgn_p2] at this
          have hpp : 0 < p ^ 2 := pow_pos hp.pos 2
          nlinarith
        have hlg : leftIdeal g = leftIdeal (ofInt p) := by
          ext y; constructor
          · rintro ⟨x, rfl⟩
            refine ⟨x * s2.conj, ?_⟩
            rw [hp_eq, mul_assoc, ← mul_assoc s2.conj, conj_mul_self, hs2_norm, Nat.cast_one,
              ofInt_one, one_mul]
          · rintro ⟨x, rfl⟩
            exact ⟨x * s2, by rw [hp_eq, mul_assoc]⟩
        rw [hlg, leftIdeal_index_ofInt p hp.pos, ← mul_pow,
          show p ^ 4 = (p ^ 2) ^ 2 by ring, ← mul_pow, ← hgn_p2, hs1_norm]

/-- The Hopf map `phi q = q * i * conj(q)` as a triple of integers `(x, y, z)`. -/
def phi (q : Hurwitz) : ℤ × ℤ × ℤ :=
  let r := q * iH * q.conj
  (r.b / 2, r.c / 2, r.d / 2)

lemma phi_spec (q : Hurwitz) :
    q * iH * q.conj = lipschitz 0 (phi q).1 (phi q).2.1 (phi q).2.2 := by
  have hqa := two_mul_a (q * iH) q.conj
  have hqb := two_mul_b (q * iH) q.conj
  have hqc := two_mul_c (q * iH) q.conj
  have hqd := two_mul_d (q * iH) q.conj
  have hia := two_mul_a q iH; have hib := two_mul_b q iH
  have hic := two_mul_c q iH; have hid := two_mul_d q iH
  have hia' : (q * iH).a = -q.b := by
    change 2 * (q * iH).a = q.a * 0 - q.b * 2 - q.c * 0 - q.d * 0 at hia; omega
  have hib' : (q * iH).b = q.a := by
    change 2 * (q * iH).b = q.a * 2 + q.b * 0 + q.c * 0 - q.d * 0 at hib; omega
  have hic' : (q * iH).c = q.d := by
    change 2 * (q * iH).c = q.a * 0 - q.b * 0 + q.c * 0 + q.d * 2 at hic; omega
  have hid' : (q * iH).d = -q.c := by
    change 2 * (q * iH).d = q.a * 0 + q.b * 0 - q.c * 2 + q.d * 0 at hid; omega
  rw [hia', hib', hic', hid'] at hqa hqb hqc hqd
  change 2 * (q * iH * q.conj).a = -q.b * q.a - q.a * (-q.b) - q.d * (-q.c) - (-q.c) * (-q.d) at hqa
  change 2 * (q * iH * q.conj).b = -q.b * (-q.b) + q.a * q.a + q.d * (-q.d) - (-q.c) * (-q.c) at hqb
  change 2 * (q * iH * q.conj).c = -q.b * (-q.c) - q.a * (-q.d) + q.d * q.a + (-q.c) * (-q.b) at hqc
  change 2 * (q * iH * q.conj).d = -q.b * (-q.d) + q.a * (-q.c) - q.d * (-q.b) + (-q.c) * q.a at hqd
  have ha0 : (q * iH * q.conj).a = 0 := by linarith
  have hp1 := (q * iH * q.conj).par1
  have hp2 := (q * iH * q.conj).par2
  have hp3 := (q * iH * q.conj).par3
  rw [ha0] at hp1
  exact ext ha0 (by dsimp [phi, lipschitz]; omega) (by dsimp [phi, lipschitz]; omega)
    (by dsimp [phi, lipschitz]; omega)

lemma phi_sq_sum (q : Hurwitz) :
    (phi q).1 ^ 2 + (phi q).2.1 ^ 2 + (phi q).2.2 ^ 2 = (q.norm : ℤ) ^ 2 := by
  have h1 := norm_lipschitz 0 (phi q).1 (phi q).2.1 (phi q).2.2
  rw [← phi_spec q, norm_mul, norm_mul, norm_iH, norm_conj] at h1
  push_cast at h1
  linarith

def IsPrimTriple (t : ℤ × ℤ × ℤ) : Prop :=
  Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs = 1

lemma isPrimTriple_iff_no_prime_dvd (t : ℤ × ℤ × ℤ) (hne : t ≠ (0, 0, 0)) :
    IsPrimTriple t ↔ ∀ p : ℕ, Nat.Prime p → ¬ ((p : ℤ) ∣ t.1 ∧ (p : ℤ) ∣ t.2.1 ∧ (p : ℤ) ∣ t.2.2) := by
  unfold IsPrimTriple
  constructor
  · intro hg p hp ⟨h1, h2, h3⟩
    have h1' : p ∣ t.1.natAbs := Int.natCast_dvd.mp h1
    have h2' : p ∣ t.2.1.natAbs := Int.natCast_dvd.mp h2
    have h3' : p ∣ t.2.2.natAbs := Int.natCast_dvd.mp h3
    have : p ∣ Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd h1' h2') h3'
    rw [hg] at this
    exact hp.not_dvd_one this
  · intro hall
    by_contra hne1
    have hpos : 0 < Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs := by
      by_contra h0
      have hg0 : Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs = 0 := by omega
      have h3 : t.2.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
      have h12 : Nat.gcd t.1.natAbs t.2.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
      have h1 : t.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h12).1
      have h2 : t.2.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h12).2
      exact hne (by ext <;> [exact Int.natAbs_eq_zero.mp h1; exact Int.natAbs_eq_zero.mp h2;
        exact Int.natAbs_eq_zero.mp h3])
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have h1 : p ∣ t.1.natAbs := hpd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have h2 : p ∣ t.2.1.natAbs := hpd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have h3 : p ∣ t.2.2.natAbs := hpd.trans (Nat.gcd_dvd_right _ _)
    exact hall p hp ⟨Int.natCast_dvd.mpr h1, Int.natCast_dvd.mpr h2, Int.natCast_dvd.mpr h3⟩

/-- Key 6-line Lemma: if `q` has odd norm `d`, `phi q` is primitive, and `c + e*i ∈ H*q`,
then `d ∣ c` and `d ∣ e`. -/
theorem dvd_of_gaussian_mem_left_ideal {q w : Hurwitz} {c e : ℤ}
    (hodd : Odd q.norm) (hprim : IsPrimTriple (phi q))
    (hmem : lipschitz c e 0 0 = w * q) :
    (q.norm : ℤ) ∣ c ∧ (q.norm : ℤ) ∣ e := by
  set d := q.norm
  have hd_pos : 0 < d := by rcases hodd with ⟨k, hk⟩; omega
  set g := Nat.gcd c.natAbs (Nat.gcd e.natAbs d)
  have hg_dvd_c : (g : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_e : (g : ℤ) ∣ e := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hg_dvd_d : g ∣ d := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  suffices hgd : g = d by
    rw [← hgd]; exact ⟨hg_dvd_c, hg_dvd_e⟩
  by_contra hne
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d hd_pos
  obtain ⟨d0, hd0⟩ := hg_dvd_d
  have hd0_ne1 : d0 ≠ 1 := fun h => hne (by rw [hd0, h, mul_one])
  obtain ⟨p, hp, hpd0⟩ := Nat.exists_prime_and_dvd hd0_ne1
  have hp_dvd_d : p ∣ d := hpd0.trans ⟨g, by linarith⟩
  have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd_d
  obtain ⟨c0, hc0⟩ := hg_dvd_c
  obtain ⟨e0, he0⟩ := hg_dvd_e
  obtain ⟨d1, hd1⟩ := hpd0
  have hnot_both : ¬ ((p : ℤ) ∣ c0 ∧ (p : ℤ) ∣ e0) := by
    rintro ⟨⟨c1, hc1⟩, ⟨e1, he1⟩⟩
    have hpg_c : g * p ∣ c.natAbs := by
      have : ((g * p : ℕ) : ℤ) ∣ c := ⟨c1, by rw [hc0, hc1]; push_cast; ring⟩
      exact Int.natCast_dvd.mp this
    have hpg_e : g * p ∣ e.natAbs := by
      have : ((g * p : ℕ) : ℤ) ∣ e := ⟨e1, by rw [he0, he1]; push_cast; ring⟩
      exact Int.natCast_dvd.mp this
    have hpg_d : g * p ∣ d := ⟨d1, by rw [hd0, hd1]; ring⟩
    have hpg_g : g * p ∣ g := Nat.dvd_gcd hpg_c (Nat.dvd_gcd hpg_e hpg_d)
    have hle := Nat.le_of_dvd hg_pos hpg_g
    have := hp.one_lt
    nlinarith
  have hmul_r : lipschitz c e 0 0 * q.conj = ofInt d * w := by
    rw [hmem, mul_assoc, mul_conj_self, mul_ofInt]
  have hdiv_g : lipschitz c0 e0 0 0 * q.conj = ofInt d0 * w := by
    apply ofInt_cancel (n := (g : ℤ)) (Int.natCast_ne_zero.mpr hg_pos.ne')
    calc ofInt g * (lipschitz c0 e0 0 0 * q.conj)
        = (ofInt g * lipschitz c0 e0 0 0) * q.conj := (mul_assoc _ _ _).symm
      _ = lipschitz c e 0 0 * q.conj := by
          congr 1
          rw [ofInt_mul]
          exact ext (by change (g : ℤ) * (2 * c0) = 2 * c; rw [hc0]; ring)
            (by change (g : ℤ) * (2 * e0) = 2 * e; rw [he0]; ring)
            (by simp [lipschitz]) (by simp [lipschitz])
      _ = ofInt d * w := hmul_r
      _ = ofInt g * (ofInt d0 * w) := by
          rw [← mul_assoc, ofInt_mul_ofInt, hd0]; push_cast; rfl
  have hconj_eq : q * lipschitz c0 (-e0) 0 0 = ofInt p * (ofInt d1 * w.conj) := by
    have h1 := congrArg conj hdiv_g
    rw [conj_mul, conj_conj, conj_mul, conj_ofInt, mul_ofInt] at h1
    have hcl : (lipschitz c0 e0 0 0).conj = lipschitz c0 (-e0) 0 0 :=
      ext rfl (by change -(2 * e0) = 2 * (-e0); ring) (by simp [conj, lipschitz])
        (by simp [conj, lipschitz])
    rw [hcl, hd1] at h1
    rw [h1, ← mul_assoc, ofInt_mul_ofInt]; push_cast; rfl
  set z := ofInt d1 * w.conj
  have hsplit : lipschitz c0 (-e0) 0 0 = ofInt c0 - ofInt e0 * iH := by
    rw [ofInt_mul]
    exact ext (by change 2 * c0 = 2 * c0 - e0 * 0; ring)
      (by change 2 * (-e0) = 0 - e0 * 2; ring) (by simp [lipschitz, ofInt, iH])
      (by simp [lipschitz, ofInt, iH])
  have hrel : ofInt c0 * q = ofInt e0 * (q * iH) + ofInt p * z := by
    rw [hsplit, mul_sub, mul_ofInt, ← mul_assoc, mul_ofInt q] at hconj_eq
    have : ofInt c0 * q - ofInt e0 * (q * iH) = ofInt p * z := by
      simpa [mul_assoc] using hconj_eq
    exact eq_add_of_sub_eq this
  have hphi_eq1 : ofInt c0 * (q * iH * q.conj) =
      ofInt (-e0 * d) + ofInt p * (z * iH * q.conj) := by
    have h1 := congrArg (fun t => t * (iH * q.conj)) hrel
    simp only [add_mul] at h1
    calc ofInt c0 * (q * iH * q.conj)
        = (ofInt c0 * q) * (iH * q.conj) := by noncomm_ring
      _ = ofInt e0 * (q * iH) * (iH * q.conj) + ofInt p * z * (iH * q.conj) := h1
      _ = ofInt e0 * (q * (iH * iH) * q.conj) + ofInt p * (z * iH * q.conj) := by noncomm_ring
      _ = ofInt (-e0 * d) + ofInt p * (z * iH * q.conj) := by
          rw [iH_mul_iH, mul_ofInt, ← mul_assoc (ofInt (-1)), mul_ofInt q,
            mul_assoc (ofInt (-1)), mul_conj_self, ← mul_assoc, ofInt_mul_ofInt,
            ofInt_mul_ofInt]
          congr 2; ring
  have hphi_eq2 : ofInt e0 * (q * iH * q.conj) =
      ofInt (c0 * d) - ofInt p * (z * q.conj) := by
    have h1 := congrArg (fun t => t * q.conj) hrel
    simp only [add_mul] at h1
    have h2 : ofInt c0 * ofInt d = ofInt e0 * (q * iH * q.conj) + ofInt p * (z * q.conj) := by
      calc ofInt c0 * ofInt d = ofInt c0 * (q * q.conj) := by rw [mul_conj_self]
        _ = (ofInt c0 * q) * q.conj := by noncomm_ring
        _ = ofInt e0 * (q * iH) * q.conj + ofInt p * z * q.conj := h1
        _ = ofInt e0 * (q * iH * q.conj) + ofInt p * (z * q.conj) := by noncomm_ring
    rw [ofInt_mul_ofInt] at h2
    exact eq_sub_of_add_eq h2.symm
  have hdvd_from : ∀ (m : ℤ) (s : ℤ) (rem : Hurwitz),
      ofInt m * (q * iH * q.conj) = ofInt s + ofInt p * rem →
      ¬ ((p : ℤ) ∣ m) → False := by
    intro m s rem heq hm_ndvd
    rw [phi_spec q, ofInt_mul, ofInt_mul] at heq
    have hb := congrArg Hurwitz.b heq
    have hc := congrArg Hurwitz.c heq
    have hd := congrArg Hurwitz.d heq
    change m * (2 * (phi q).1) = 0 + (p : ℤ) * rem.b at hb
    change m * (2 * (phi q).2.1) = 0 + (p : ℤ) * rem.c at hc
    change m * (2 * (phi q).2.2) = 0 + (p : ℤ) * rem.d at hd
    have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_ndvd_2 : ¬ ((p : ℤ) ∣ 2) := by
      intro h2; have := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h2)
      rcases hp_odd with ⟨k, hk⟩; omega
    have h_ext : ∀ v r : ℤ, m * (2 * v) = 0 + (p : ℤ) * r → (p : ℤ) ∣ v := by
      intro v r hv
      have h1 : (p : ℤ) ∣ (2 * m) * v := ⟨r, by linarith⟩
      have h2 : ¬ ((p : ℤ) ∣ 2 * m) := fun h =>
        (hprime_int.dvd_or_dvd h).elim hp_ndvd_2 hm_ndvd
      exact (hprime_int.dvd_or_dvd h1).resolve_left h2
    have hdvd1 := h_ext _ _ hb
    have hdvd2 := h_ext _ _ hc
    have hdvd3 := h_ext _ _ hd
    have hne0 : phi q ≠ (0, 0, 0) := by
      intro h0
      have hsq := phi_sq_sum q
      rw [h0] at hsq
      have : (d : ℤ) ^ 2 = 0 := by linarith
      have : d = 0 := by nlinarith
      omega
    exact (isPrimTriple_iff_no_prime_dvd (phi q) hne0).mp hprim p hp ⟨hdvd1, hdvd2, hdvd3⟩
  by_cases hpc0 : (p : ℤ) ∣ c0
  · have hpe0 : ¬ ((p : ℤ) ∣ e0) := fun h => hnot_both ⟨hpc0, h⟩
    have hphi_eq2' : ofInt e0 * (q * iH * q.conj) =
        ofInt (c0 * d) + ofInt p * (-(z * q.conj)) := by
      rw [hphi_eq2, mul_neg, sub_eq_add_neg]
    exact hdvd_from e0 (c0 * d) (-(z * q.conj)) hphi_eq2' hpe0
  · exact hdvd_from c0 (-e0 * d) (z * iH * q.conj) hphi_eq1 hpc0

/-- Fiber lemma: if `phi w1 = phi w2` is primitive and `w1.norm = w2.norm = d` (odd),
then `w1 = w2 * u` for some `u ∈ {1, -1, iH, -iH}`. -/
theorem phi_eq_imp_right_unit {w1 w2 : Hurwitz} (hnorm : w1.norm = w2.norm)
    (hodd : Odd w1.norm) (hprim : IsPrimTriple (phi w1)) (heq : phi w1 = phi w2) :
    w1 = w2 ∨ w1 = w2 * (-1) ∨ w1 = w2 * iH ∨ w1 = w2 * (-iH) := by
  set d := w1.norm
  have hd_pos : 0 < d := by rcases hodd with ⟨k, hk⟩; omega
  have hspec : w1 * iH * w1.conj = w2 * iH * w2.conj := by
    rw [phi_spec w1, phi_spec w2, heq]
  have hcomm : (w2.conj * w1) * iH = iH * (w2.conj * w1) := by
    apply ofInt_cancel (n := (d : ℤ)) (Int.natCast_ne_zero.mpr hd_pos.ne')
    calc ofInt d * ((w2.conj * w1) * iH)
        = w2.conj * (w1 * iH * ofInt d) := by rw [mul_ofInt]; noncomm_ring
      _ = w2.conj * (w1 * iH * (w1.conj * w1)) := by rw [conj_mul_self]
      _ = w2.conj * ((w1 * iH * w1.conj) * w1) := by noncomm_ring
      _ = w2.conj * ((w2 * iH * w2.conj) * w1) := by rw [hspec]
      _ = (w2.conj * w2) * (iH * (w2.conj * w1)) := by noncomm_ring
      _ = ofInt d * (iH * (w2.conj * w1)) := by rw [conj_mul_self, hnorm]
  set x := w2.conj * w1
  have hxc : x.c = 0 := by
    have h1 := two_mul_c x iH; have h2 := two_mul_c iH x
    rw [hcomm] at h1
    change 2 * (iH * x).c = x.a * 0 - x.b * 0 + x.c * 0 + x.d * 2 at h1
    change 2 * (iH * x).c = 0 * x.c - 2 * x.d + 0 * x.a + 0 * x.b at h2
    have hxd : x.d = 0 := by linarith
    have h3 := two_mul_d x iH; have h4 := two_mul_d iH x
    rw [hcomm] at h3
    change 2 * (iH * x).d = x.a * 0 + x.b * 0 - x.c * 2 + x.d * 0 at h3
    change 2 * (iH * x).d = 0 * x.d + 2 * x.c - 0 * x.b + 0 * x.a at h4
    linarith
  have hxd : x.d = 0 := by
    have h1 := two_mul_c x iH; have h2 := two_mul_c iH x
    rw [hcomm] at h1
    change 2 * (iH * x).c = x.a * 0 - x.b * 0 + x.c * 0 + x.d * 2 at h1
    change 2 * (iH * x).c = 0 * x.c - 2 * x.d + 0 * x.a + 0 * x.b at h2
    linarith
  have hx_lip : x = lipschitz (x.a / 2) (x.b / 2) 0 0 := by
    have hp1 := x.par1; have hp2 := x.par2; have hp3 := x.par3
    rw [hxd] at hp3; rw [hxc] at hp2
    exact ext (by dsimp [lipschitz]; omega) (by dsimp [lipschitz]; omega) hxc hxd
  have hdvd := dvd_of_gaussian_mem_left_ideal hodd hprim hx_lip.symm
  obtain ⟨u0, hu0⟩ := hdvd.1
  obtain ⟨u1, hu1⟩ := hdvd.2
  have hnx : x.norm = d ^ 2 := by
    rw [norm_mul, norm_conj, ← hnorm, sq]
  have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
    have hnl := norm_lipschitz (x.a / 2) (x.b / 2) 0 0
    rw [← hx_lip, hnx, hu0, hu1] at hnl
    have : (d : ℤ) ^ 2 * (u0 ^ 2 + u1 ^ 2) = (d : ℤ) ^ 2 * 1 := by push_cast at hnl; linarith
    have hd2 : (d : ℤ) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hd2 this
  have h_from : ∀ u : Hurwitz, x = ofInt d * u → w1 = w2 * u := by
    intro u hu
    apply ofInt_cancel (n := (d : ℤ)) (Int.natCast_ne_zero.mpr hd_pos.ne')
    calc ofInt d * w1 = (w2 * w2.conj) * w1 := by rw [mul_conj_self, ← hnorm]
      _ = w2 * x := by noncomm_ring
      _ = w2 * (ofInt d * u) := by rw [hu]
      _ = ofInt d * (w2 * u) := by rw [← mul_assoc, mul_ofInt, mul_assoc]
  have hcases : (u0 = 1 ∧ u1 = 0) ∨ (u0 = -1 ∧ u1 = 0) ∨ (u0 = 0 ∧ u1 = 1) ∨ (u0 = 0 ∧ u1 = -1) := by
    have h0 : -1 ≤ u0 ∧ u0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have h1 : -1 ≤ u1 ∧ u1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have h0' : u0 = -1 ∨ u0 = 0 ∨ u0 = 1 := by omega
    have h1' : u1 = -1 ∨ u1 = 0 ∨ u1 = 1 := by omega
    rcases h0' with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; exact h_from 1 (by rw [mul_one, hx_lip, hu0, hu1]; exact ext (by change _ = 2 * (d : ℤ); ring) (by simp [lipschitz, ofInt]) rfl rfl)
  · right; left; exact h_from (-1) (by rw [hx_lip, hu0, hu1, ofInt_mul]; exact ext (by change 2 * ((d : ℤ) * (-1)) = (d : ℤ) * (-2); ring) (by simp [lipschitz, ofInt]) rfl rfl)
  · right; right; left; exact h_from iH (by rw [hx_lip, hu0, hu1, ofInt_mul]; exact ext (by simp [lipschitz, iH]) (by change 2 * ((d : ℤ) * 1) = (d : ℤ) * 2; ring) rfl rfl)
  · right; right; right; exact h_from (-iH) (by rw [hx_lip, hu0, hu1, ofInt_mul]; exact ext (by simp [lipschitz, iH]) (by change 2 * ((d : ℤ) * (-1)) = (d : ℤ) * (-2); ring) rfl rfl)

/-- Every primitive pure integer quaternion `v` of norm `d^2` (odd `d > 1`) is in the image of `phi`. -/
theorem exists_phi_eq {d : ℕ} (hodd : Odd d) (hd1 : 1 < d) {x y z : ℤ}
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = (d : ℤ) ^ 2) (hprim : IsPrimTriple (x, y, z)) :
    ∃ w : Hurwitz, w.norm = d ∧ phi w = (x, y, z) := by
  let v : Hurwitz := lipschitz 0 x y z
  have hv_conj : v.conj = -v := ext (by simp [v, conj, lipschitz]) rfl rfl rfl
  have hv_norm : v.norm = d ^ 2 := by
    zify; rw [norm_lipschitz]; linarith
  have hv_sq : v * v = ofInt (-(d : ℤ) ^ 2) := by
    calc v * v = -(v * (-v)) := by noncomm_ring
      _ = -(v * v.conj) := by rw [hv_conj]
      _ = -(ofInt (v.norm)) := by rw [mul_conj_self]
      _ = ofInt (-(d : ℤ) ^ 2) := by rw [hv_norm, ← ofInt_neg]; push_cast; rfl
  let m : Hurwitz := v + ofInt d * iH
  have hm_rel : v * m = ofInt d * (m * iH) := by
    calc v * m = v * v + v * (ofInt d * iH) := mul_add _ _ _
      _ = ofInt (-(d : ℤ) ^ 2) + ofInt d * (v * iH) := by rw [hv_sq, ← mul_assoc, mul_ofInt v, mul_assoc]
      _ = ofInt d * (v * iH + ofInt d * ofInt (-1)) := by
          rw [mul_add, ← mul_assoc, ofInt_mul_ofInt, ofInt_mul_ofInt]; congr 1; ring
      _ = ofInt d * (v * iH + ofInt d * (iH * iH)) := by rw [iH_mul_iH]
      _ = ofInt d * (m * iH) := by rw [add_mul, mul_assoc]
  have hm_norm : ((m.norm : ℤ)) = 2 * (d : ℤ) * ((d : ℤ) + x) := by
    have hm_lip : m = lipschitz 0 (x + d) y z := by
      rw [ofInt_mul]
      exact ext (by simp [m, v, lipschitz, iH])
        (by change 2 * x + (d : ℤ) * 2 = 2 * (x + (d : ℤ)); ring)
        (by simp [m, v, lipschitz, iH]) (by simp [m, v, lipschitz, iH])
    rw [hm_lip, norm_lipschitz]; linarith
  obtain ⟨w, a, b, r, s, hw_eq, hm_eq, hd_eq⟩ := exists_lgcd m (ofInt d)
  have hd_pos : 0 < d := by omega
  have hw_dvd_d2 : w.norm ∣ d ^ 2 := by
    have := congrArg norm hd_eq
    rw [norm_ofInt, Int.natAbs_natCast, norm_mul] at this
    exact ⟨s.norm, this⟩
  -- Show d ∣ w.norm
  have hd_dvd_wn : d ∣ w.norm := by
    have hsum : w.conj * w = a.conj * (m.conj * m) * a +
        ofInt d * (a.conj * m.conj * b + b.conj * m * a) +
        ofInt ((d : ℤ) * d) * (b.conj * b) := by
      rw [hw_eq, conj_add, conj_mul, conj_mul, conj_ofInt]
      have hc1 : a.conj * m.conj * (ofInt d * b) = ofInt d * (a.conj * m.conj * b) := by
        rw [← mul_assoc (a.conj * m.conj), mul_ofInt, mul_assoc]
      have hc2 : b.conj * ofInt d * (m * a) = ofInt d * (b.conj * m * a) := by
        rw [mul_ofInt b.conj, mul_assoc, mul_assoc]
      have hc3 : b.conj * ofInt d * (ofInt d * b) = ofInt ((d : ℤ) * d) * (b.conj * b) := by
        rw [mul_ofInt b.conj, mul_assoc, ← mul_assoc b.conj, mul_ofInt b.conj,
          ← mul_assoc (ofInt d), ofInt_mul_ofInt, mul_assoc]
      calc (a.conj * m.conj + b.conj * ofInt d) * (m * a + ofInt d * b)
          = a.conj * m.conj * (m * a) + a.conj * m.conj * (ofInt d * b) +
            b.conj * ofInt d * (m * a) + b.conj * ofInt d * (ofInt d * b) := by noncomm_ring
        _ = a.conj * (m.conj * m) * a +
            ofInt d * (a.conj * m.conj * b + b.conj * m * a) +
            ofInt ((d : ℤ) * d) * (b.conj * b) := by
            rw [hc1, hc2, hc3, mul_add]; noncomm_ring
    rw [conj_mul_self, conj_mul_self, conj_mul_self] at hsum
    have ht1 : a.conj * ofInt m.norm * a = ofInt ((m.norm : ℤ) * a.norm) := by
      rw [mul_ofInt a.conj, mul_assoc, conj_mul_self, ofInt_mul_ofInt]
    rw [ht1, hm_norm] at hsum
    have ha := congrArg Hurwitz.a hsum
    simp only [Add.add, ofInt_mul] at ha
    change 2 * (w.norm : ℤ) = 2 * (2 * (d : ℤ) * ((d : ℤ) + x) * (a.norm : ℤ)) +
      (d : ℤ) * (a.conj * m.conj * b + b.conj * m * a).a +
      ((d : ℤ) * (d : ℤ)) * (2 * (b.norm : ℤ)) at ha
    have h2d : (d : ℤ) ∣ 2 * (w.norm : ℤ) := by
      refine ⟨4 * ((d : ℤ) + x) * a.norm + (a.conj * m.conj * b + b.conj * m * a).a +
        2 * d * b.norm, ?_⟩
      linarith
    have hcop : IsCoprime (d : ℤ) 2 := by
      rw [← Int.gcd_eq_one_iff_coprime]
      have : Nat.gcd d 2 = 1 := Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.mpr hodd)
      simpa using this
    exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left h2d)
  -- Show w.norm = d
  have hw_norm : w.norm = d := by
    obtain ⟨k, hk⟩ := hd_dvd_wn
    have hns : d * s.norm * k = d * d := by
      have := congrArg norm hd_eq
      rw [norm_ofInt, Int.natAbs_natCast, norm_mul, hk] at this
      linarith
    have hk_dvd_d : k ∣ d := ⟨s.norm, by
      have : s.norm * k = d := Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
      linarith⟩
    have hsn : s.norm = d / k := by
      have : k * s.norm = d := Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
      have hk0 : k ≠ 0 := fun h => by rw [h, zero_mul] at this; omega
      exact (Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hk0) this.symm).symm
    have hks : w = ofInt k * s.conj := by
      have h1 : ofInt (s.norm) * w = ofInt d * s.conj := by
        calc ofInt s.norm * w = w * ofInt s.norm := (mul_ofInt w _).symm
          _ = w * (s * s.conj) := by rw [mul_conj_self]
          _ = (w * s) * s.conj := (mul_assoc _ _ _).symm
          _ = ofInt d * s.conj := by rw [← hd_eq]
      have hks_eq : (d : ℤ) = (s.norm : ℤ) * (k : ℤ) := by
        have : s.norm * k = d := Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
        exact_mod_cast this.symm
      have hsn_ne0 : (s.norm : ℤ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hks_eq; omega
      apply ofInt_cancel hsn_ne0
      rw [h1, ← mul_assoc, ofInt_mul_ofInt, hks_eq]
    have hk_dvd_v : ∃ u : Hurwitz, v = ofInt k * u := by
      refine ⟨s.conj * r - ofInt (d / k) * iH, ?_⟩
      have hkd : (k : ℤ) * (d / k : ℕ) = d := by exact_mod_cast Nat.mul_div_cancel' hk_dvd_d
      calc v = m - ofInt d * iH := by dsimp only [m]; abel
        _ = ofInt k * (s.conj * r) - ofInt k * (ofInt (d / k) * iH) := by
            rw [hm_eq, hks, mul_assoc, ← mul_assoc (ofInt k), ofInt_mul_ofInt, hkd]
        _ = ofInt k * (s.conj * r - ofInt (d / k) * iH) := (mul_sub _ _ _).symm
    obtain ⟨u, hu⟩ := hk_dvd_v
    rw [ofInt_mul] at hu
    have hb := congrArg Hurwitz.b hu
    have hc := congrArg Hurwitz.c hu
    have hd' := congrArg Hurwitz.d hu
    change 2 * x = (k : ℤ) * u.b at hb
    change 2 * y = (k : ℤ) * u.c at hc
    change 2 * z = (k : ℤ) * u.d at hd'
    have hk_odd : Odd k := hodd.of_dvd_nat hk_dvd_d
    have hcopk : IsCoprime (k : ℤ) 2 := by
      rw [← Int.gcd_eq_one_iff_coprime]
      have : Nat.gcd k 2 = 1 := Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.mpr hk_odd)
      simpa using this
    have hk1 : k ∣ x.natAbs := Int.natCast_dvd.mp (hcopk.dvd_of_dvd_mul_left ⟨u.b, hb⟩)
    have hk2 : k ∣ y.natAbs := Int.natCast_dvd.mp (hcopk.dvd_of_dvd_mul_left ⟨u.c, hc⟩)
    have hk3 : k ∣ z.natAbs := Int.natCast_dvd.mp (hcopk.dvd_of_dvd_mul_left ⟨u.d, hd'⟩)
    have hk_gcd : k ∣ Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd hk1 hk2) hk3
    rw [hprim] at hk_gcd
    have hk_eq1 : k = 1 := Nat.dvd_one.mp hk_gcd
    rw [hk, hk_eq1, mul_one]
  -- Now compute w.conj * v * w = d^2 * u with u ∈ {±i, ±j, ±k}
  set z0 : Hurwitz := m * iH * a + v * b
  have hvw : v * w = ofInt d * z0 := by
    calc v * w = v * (m * a + ofInt d * b) := by rw [hw_eq]
      _ = (v * m) * a + (v * ofInt d) * b := by noncomm_ring
      _ = ofInt d * (m * iH) * a + ofInt d * (v * b) := by rw [hm_rel, mul_ofInt v, mul_assoc]
      _ = ofInt d * z0 := by dsimp only [z0]; noncomm_ring
  have hwv : w.conj * v = ofInt d * (-z0.conj) := by
    have h1 := congrArg conj hvw
    rw [conj_mul, hv_conj, mul_neg, conj_mul, conj_ofInt, mul_ofInt] at h1
    have h2 : w.conj * v = -(ofInt d * z0.conj) := neg_eq_iff_eq_neg.mp h1.symm
    rw [h2, mul_neg]
  set u : Hurwitz := r * iH * a - z0.conj * b
  have hconj_vw : w.conj * v * w = ofInt ((d : ℤ) ^ 2) * u := by
    have hwm : w.conj * m = ofInt d * r := by
      rw [hm_eq, ← mul_assoc, conj_mul_self, hw_norm]
    calc w.conj * v * w = w.conj * (v * (m * a + ofInt d * b)) := by rw [hw_eq, mul_assoc]
      _ = w.conj * ((v * m) * a) + w.conj * (v * (ofInt d * b)) := by noncomm_ring
      _ = w.conj * (ofInt d * (m * iH) * a) + (w.conj * v) * (ofInt d * b) := by
          rw [hm_rel]; noncomm_ring
      _ = ofInt d * ((w.conj * m) * iH * a) + (ofInt d * (-z0.conj)) * (ofInt d * b) := by
          rw [hwv, ← mul_assoc (ofInt d), mul_ofInt w.conj]
          congr 1; noncomm_ring
      _ = ofInt d * (ofInt d * (r * iH * a)) - ofInt d * (ofInt d * (z0.conj * b)) := by
          rw [hwm, mul_neg, neg_mul, ← mul_assoc (-z0.conj), mul_ofInt (-z0.conj)]
          noncomm_ring
      _ = ofInt ((d : ℤ) ^ 2) * u := by
          dsimp only [u]; rw [← mul_assoc, ← mul_assoc, ofInt_mul_ofInt, sq]; noncomm_ring
  have hu_norm : u.norm = 1 := by
    have h1 := congrArg norm hconj_vw
    rw [norm_mul, norm_mul, norm_conj, hw_norm, hv_norm, norm_mul, norm_ofInt] at h1
    have hd4 : 0 < d ^ 4 := pow_pos hd_pos 4
    have h2 : ((d : ℤ) ^ 2).natAbs ^ 2 = d ^ 4 := by
      have : ((d : ℤ) ^ 2).natAbs = d ^ 2 := by exact_mod_cast Int.natAbs_natCast (d ^ 2)
      rw [this]; ring
    rw [h2] at h1
    nlinarith
  have hu_pure : u.a = 0 := by
    have h1 := congrArg conj hconj_vw
    rw [conj_mul, conj_mul, conj_conj, hv_conj, mul_neg, neg_mul, conj_mul, conj_ofInt,
      mul_ofInt, hconj_vw] at h1
    have h2 : ofInt ((d : ℤ) ^ 2) * u.conj = ofInt ((d : ℤ) ^ 2) * (-u) := by
      rw [mul_neg]; exact h1.symm
    have h3 : u.conj = -u := ofInt_cancel (by positivity) h2
    have ha := congrArg Hurwitz.a h3
    change u.a = -u.a at ha
    omega
  have hu_cases : u = iH ∨ u = -iH ∨ u = jH ∨ u = -jH ∨ u = kH ∨ u = -kH := by
    have h4 := four_mul_norm u
    rw [hu_norm, hu_pure] at h4
    have hp1 := u.par1; have hp2 := u.par2; have hp3 := u.par3
    rw [hu_pure] at hp1
    have hb : u.b = 2 * (u.b / 2) := by omega
    have hc : u.c = 2 * (u.c / 2) := by omega
    have hd' : u.d = 2 * (u.d / 2) := by omega
    set B := u.b / 2; set C := u.c / 2; set D := u.d / 2
    have hsq : B ^ 2 + C ^ 2 + D ^ 2 = 1 := by rw [hb, hc, hd'] at h4; linarith
    have hB : B = -1 ∨ B = 0 ∨ B = 1 := by
      have : -1 ≤ B ∧ B ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hB with hB | hB | hB
    · have hC : C = 0 := by nlinarith
      have hD : D = 0 := by nlinarith
      right; left; exact ext hu_pure (by omega) (by omega) (by omega)
    · have hC : C = -1 ∨ C = 0 ∨ C = 1 := by
        have : -1 ≤ C ∧ C ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
      rcases hC with hC | hC | hC
      · have hD : D = 0 := by nlinarith
        right; right; right; left; exact ext hu_pure (by omega) (by omega) (by omega)
      · have hD : D = -1 ∨ D = 1 := by
          have : D ^ 2 = 1 := by nlinarith
          have : -1 ≤ D ∧ D ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          have : D ≠ 0 := by intro h0'; rw [h0'] at hsq; omega
          omega
        rcases hD with hD | hD
        · right; right; right; right; right; exact ext hu_pure (by omega) (by omega) (by omega)
        · right; right; right; right; left; exact ext hu_pure (by omega) (by omega) (by omega)
      · have hD : D = 0 := by nlinarith
        right; right; left; exact ext hu_pure (by omega) (by omega) (by omega)
    · have hC : C = 0 := by nlinarith
      have hD : D = 0 := by nlinarith
      left; exact ext hu_pure (by omega) (by omega) (by omega)
  have hex_eps : ∃ ε : Hurwitz, ε.norm = 1 ∧ ε * iH * ε.conj = u := by
    have hconj_check : ∀ (ε t : Hurwitz),
        4 * t.a = 0 →
        4 * t.b = ε.a ^ 2 + ε.b ^ 2 - ε.c ^ 2 - ε.d ^ 2 →
        4 * t.c = 2 * (ε.b * ε.c + ε.a * ε.d) →
        4 * t.d = 2 * (ε.b * ε.d - ε.a * ε.c) →
        ε * iH * ε.conj = t := by
      intro ε t ha hb hc hd'
      have hia := two_mul_a ε iH; have hib := two_mul_b ε iH
      have hic := two_mul_c ε iH; have hid := two_mul_d ε iH
      have hia' : (ε * iH).a = -ε.b := by
        change 2 * (ε * iH).a = ε.a * 0 - ε.b * 2 - ε.c * 0 - ε.d * 0 at hia; omega
      have hib' : (ε * iH).b = ε.a := by
        change 2 * (ε * iH).b = ε.a * 2 + ε.b * 0 + ε.c * 0 - ε.d * 0 at hib; omega
      have hic' : (ε * iH).c = ε.d := by
        change 2 * (ε * iH).c = ε.a * 0 - ε.b * 0 + ε.c * 0 + ε.d * 2 at hic; omega
      have hid' : (ε * iH).d = -ε.c := by
        change 2 * (ε * iH).d = ε.a * 0 + ε.b * 0 - ε.c * 2 + ε.d * 0 at hid; omega
      have hqa := two_mul_a (ε * iH) ε.conj
      have hqb := two_mul_b (ε * iH) ε.conj
      have hqc := two_mul_c (ε * iH) ε.conj
      have hqd := two_mul_d (ε * iH) ε.conj
      rw [hia', hib', hic', hid'] at hqa hqb hqc hqd
      change 2 * (ε * iH * ε.conj).a = -ε.b * ε.a - ε.a * (-ε.b) - ε.d * (-ε.c) - (-ε.c) * (-ε.d) at hqa
      change 2 * (ε * iH * ε.conj).b = -ε.b * (-ε.b) + ε.a * ε.a + ε.d * (-ε.d) - (-ε.c) * (-ε.c) at hqb
      change 2 * (ε * iH * ε.conj).c = -ε.b * (-ε.c) - ε.a * (-ε.d) + ε.d * ε.a + (-ε.c) * (-ε.b) at hqc
      change 2 * (ε * iH * ε.conj).d = -ε.b * (-ε.d) + ε.a * (-ε.c) - ε.d * (-ε.b) + (-ε.c) * ε.a at hqd
      exact ext_mul_four (by linarith) (by linarith) (by linarith) (by linarith)
    have hnorm1 : ∀ ε : Hurwitz, ε.a ^ 2 + ε.b ^ 2 + ε.c ^ 2 + ε.d ^ 2 = 4 → ε.norm = 1 := by
      intro ε hsq; have h4 := four_mul_norm ε; omega
    rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, norm_one, hconj_check 1 iH (by rfl) (by norm_num [One.one, ofInt, iH, lipschitz])
        (by norm_num [One.one, ofInt, iH, lipschitz]) (by norm_num [One.one, ofInt, iH, lipschitz])⟩
    · exact ⟨jH, norm_jH, hconj_check jH (-iH) (by rfl) (by norm_num [jH, iH, lipschitz]; rfl)
        (by norm_num [jH, iH, lipschitz]; rfl) (by norm_num [jH, iH, lipschitz]; rfl)⟩
    · exact ⟨⟨1, 1, 1, 1, rfl, rfl, rfl⟩, hnorm1 _ (by norm_num),
        hconj_check _ jH (by rfl) (by norm_num [jH, lipschitz]) (by norm_num [jH, lipschitz]) (by norm_num [jH, lipschitz])⟩
    · exact ⟨⟨1, -1, 1, -1, rfl, rfl, rfl⟩, hnorm1 _ (by norm_num),
        hconj_check _ (-jH) (by rfl) (by norm_num [jH, lipschitz]; rfl) (by norm_num [jH, lipschitz]; rfl) (by norm_num [jH, lipschitz]; rfl)⟩
    · exact ⟨⟨1, 1, -1, 1, rfl, rfl, rfl⟩, hnorm1 _ (by norm_num),
        hconj_check _ kH (by rfl) (by norm_num [kH, lipschitz]) (by norm_num [kH, lipschitz]) (by norm_num [kH, lipschitz])⟩
    · exact ⟨⟨1, 1, 1, -1, rfl, rfl, rfl⟩, hnorm1 _ (by norm_num),
        hconj_check _ (-kH) (by rfl) (by norm_num [kH, lipschitz]; rfl) (by norm_num [kH, lipschitz]; rfl) (by norm_num [kH, lipschitz]; rfl)⟩
  obtain ⟨ε, hε_norm, hε_eq⟩ := hex_eps
  refine ⟨w * ε, by rw [norm_mul, hw_norm, hε_norm, mul_one], ?_⟩
  have hphi_wε : (w * ε) * iH * (w * ε).conj = v := by
    have h1 : w * u * w.conj = v := by
      apply ofInt_cancel (n := (d : ℤ) ^ 2) (by positivity)
      calc ofInt ((d : ℤ) ^ 2) * (w * u * w.conj)
          = w * (ofInt ((d : ℤ) ^ 2) * u) * w.conj := by rw [← mul_assoc w, mul_ofInt w]; noncomm_ring
        _ = w * (w.conj * v * w) * w.conj := by rw [hconj_vw]
        _ = (w * w.conj) * v * (w * w.conj) := by noncomm_ring
        _ = ofInt d * v * ofInt d := by rw [mul_conj_self, hw_norm]
        _ = ofInt ((d : ℤ) ^ 2) * v := by
            rw [mul_ofInt (ofInt d * v), ← mul_assoc, ofInt_mul_ofInt, sq]
    calc (w * ε) * iH * (w * ε).conj
        = w * (ε * iH * ε.conj) * w.conj := by rw [conj_mul]; noncomm_ring
      _ = w * u * w.conj := by rw [hε_eq]
      _ = v := h1
  rw [phi_spec (w * ε)] at hphi_wε
  have hb := congrArg Hurwitz.b hphi_wε
  have hc := congrArg Hurwitz.c hphi_wε
  have hd' := congrArg Hurwitz.d hphi_wε
  change 2 * (phi (w * ε)).1 = 2 * x at hb
  change 2 * (phi (w * ε)).2.1 = 2 * y at hc
  change 2 * (phi (w * ε)).2.2 = 2 * z at hd'
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- For any `w` of odd norm `d` with `phi w` primitive, there exist `a, b` with `a^2+b^2+1 ≡ 0 (mod d)`
and `a + b*i + j ∈ H*w`. -/
theorem exists_ab_mem_leftIdeal {w : Hurwitz} (hodd : Odd w.norm) (hprim : IsPrimTriple (phi w)) :
    ∃ (a b : ZMod w.norm), a ^ 2 + b ^ 2 + 1 = 0 ∧
      lipschitz a.val b.val 1 0 ∈ leftIdeal w := by
  set d := w.norm
  have hd_pos : 0 < d := by rcases hodd with ⟨k, hk⟩; omega
  haveI : NeZero d := ⟨hd_pos.ne'⟩
  have hidx : Nat.card (Hurwitz ⧸ leftIdeal w) = d ^ 2 := leftIdeal_index_eq_norm_sq w hodd
  haveI : Finite (Hurwitz ⧸ leftIdeal w) := Nat.finite_of_card_ne_zero (hidx ▸ pow_ne_zero 2 hd_pos.ne')
  haveI : Fintype (Hurwitz ⧸ leftIdeal w) := Fintype.ofFinite _
  let ψ : (ZMod d × ZMod d) → (Hurwitz ⧸ leftIdeal w) :=
    fun p => QuotientAddGroup.mk (lipschitz p.1.val p.2.val 0 0)
  have hinj : Function.Injective ψ := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
    have hmem : lipschitz ((a1.val : ℤ) - a2.val) ((b1.val : ℤ) - b2.val) 0 0 ∈ leftIdeal w := by
      have h1 : lipschitz a1.val b1.val 0 0 - lipschitz a2.val b2.val 0 0 ∈ leftIdeal w := by
        have := (QuotientAddGroup.eq).mp heq.symm
        simpa [sub_eq_add_neg, add_comm] using (leftIdeal w).neg_mem this
      have h2 : lipschitz a1.val b1.val 0 0 - lipschitz a2.val b2.val 0 0 =
          lipschitz ((a1.val : ℤ) - a2.val) ((b1.val : ℤ) - b2.val) 0 0 :=
        ext (by change 2 * (a1.val : ℤ) - 2 * a2.val = 2 * ((a1.val : ℤ) - a2.val); ring)
          (by change 2 * (b1.val : ℤ) - 2 * b2.val = 2 * ((b1.val : ℤ) - b2.val); ring) rfl rfl
      rwa [h2] at h1
    rcases hmem with ⟨r, hr⟩
    have hdvd := dvd_of_gaussian_mem_left_ideal hodd hprim hr
    have ha : a1 = a2 := by
      have : ((a1.val : ℤ) - a2.val : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd.1
      push_cast at this
      simpa [ZMod.natCast_zmod_val] using sub_eq_zero.mp this
    have hb : b1 = b2 := by
      have : ((b1.val : ℤ) - b2.val : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd.2
      push_cast at this
      simpa [ZMod.natCast_zmod_val] using sub_eq_zero.mp this
    exact Prod.ext ha hb
  have hcard_eq : Fintype.card (ZMod d × ZMod d) = Fintype.card (Hurwitz ⧸ leftIdeal w) := by
    rw [Fintype.card_prod, ZMod.card, ← sq, ← Nat.card_eq_fintype_card, hidx]
  have hsurj : Function.Surjective ψ := (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, hcard_eq⟩ |>.2
  obtain ⟨⟨a, b⟩, hab⟩ := hsurj (QuotientAddGroup.mk (-jH))
  have hmem : lipschitz a.val b.val 1 0 ∈ leftIdeal w := by
    have h1 : lipschitz a.val b.val 0 0 - (-jH) ∈ leftIdeal w := by
      have := (QuotientAddGroup.eq).mp hab.symm
      simpa [sub_eq_add_neg, add_comm] using (leftIdeal w).neg_mem this
    have h2 : lipschitz a.val b.val 0 0 - (-jH) = lipschitz a.val b.val 1 0 :=
      ext (by simp [lipschitz, jH]) (by simp [lipschitz, jH])
        (by change 0 - (-2) = 2 * 1; ring) (by simp [lipschitz, jH])
    rwa [h2] at h1
  refine ⟨a, b, ?_, hmem⟩
  rcases hmem with ⟨r, hr⟩
  have hn := congrArg norm hr
  rw [norm_mul] at hn
  have hnl := norm_lipschitz a.val b.val 1 0
  rw [hn] at hnl
  have hdvd : (d : ℤ) ∣ (a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + 1 := ⟨r.norm, by push_cast at hnl; linarith⟩
  have hz : (((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + 1 : ℤ) : ZMod d) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd
  push_cast at hz
  simpa [ZMod.natCast_zmod_val] using hz

/-- The set of primitive integer solutions `(x, y, z)` to `x^2 + y^2 + z^2 = d^2`. -/
def Tset (d : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d) ×ˢ Finset.Icc (-(d : ℤ)) d).map
    ⟨fun p => (p.1.1, p.1.2, p.2), fun p1 p2 h => by
      rcases p1 with ⟨⟨a1, b1⟩, c1⟩; rcases p2 with ⟨⟨a2, b2⟩, c2⟩; simp_all⟩
  |>.filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (d : ℤ) ^ 2 ∧
    Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs = 1)

lemma mem_Tset_iff (d : ℕ) (t : ℤ × ℤ × ℤ) :
    t ∈ Tset d ↔ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (d : ℤ) ^ 2 ∧ IsPrimTriple t := by
  unfold Tset IsPrimTriple
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_Icc,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨((t.1, t.2.1), t.2.2), ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩, rfl⟩, h1, h2⟩ <;> nlinarith

/-- The set of solutions `(a, b) ∈ (ZMod d)^2` to `a^2 + b^2 + 1 = 0`. -/
def Sset (d : ℕ) [NeZero d] : Finset (ZMod d × ZMod d) :=
  Finset.univ.filter (fun p => p.1 ^ 2 + p.2 ^ 2 + 1 = 0)

/-- Exact Hurwitz formula: for odd `d > 1`, `|Tset d| = 6 * |Sset d|`. -/
theorem card_Tset_eq_six_mul_card_Sset {d : ℕ} (hodd : Odd d) (hd1 : 1 < d) :
    haveI : NeZero d := ⟨by omega⟩
    (Tset d).card = 6 * (Sset d).card := by
  haveI : NeZero d := ⟨by omega⟩
  have hd_pos : 0 < d := by omega
  -- For each p = (a, b) ∈ Sset d, choose q(p) = rgcd (a + b*i + j, d) with norm d and primitive phi
  have hq_exists : ∀ p : ZMod d × ZMod d, p ∈ Sset d →
      ∃ q : Hurwitz, q.norm = d ∧ IsPrimTriple (phi q) ∧
        lipschitz p.1.val p.2.val 1 0 ∈ leftIdeal q ∧ ofInt d ∈ leftIdeal q ∧
        ∃ r1 r2 : Hurwitz, q = r1 * lipschitz p.1.val p.2.val 1 0 + r2 * ofInt d := by
    intro p hp
    have hpeq : p.1 ^ 2 + p.2 ^ 2 + 1 = 0 := (Finset.mem_filter.mp hp).2
    let u := lipschitz p.1.val p.2.val 1 0
    have hd_dvd_nu : d ∣ u.norm := by
      have h1 : (((p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 + 1 : ℤ) : ZMod d) = 0 := by
        push_cast; simpa [ZMod.natCast_zmod_val] using hpeq
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp h1
      have hnu := norm_lipschitz p.1.val p.2.val 1 0
      exact Int.natCast_dvd_natCast.mp (by rw [hnu]; simpa using h2)
    obtain ⟨q, r1, r2, s1, s2, hq_eq, hu_eq, hd_eq⟩ := exists_rgcd u (ofInt d)
    -- Show d ∣ q.norm
    have hd_dvd_qn : d ∣ q.norm := by
      have hsum : q * q.conj = r1 * (u * u.conj) * r1.conj +
          ofInt d * (r1 * u * r2.conj + r2 * u.conj * r1.conj) +
          ofInt ((d : ℤ) * d) * (r2 * r2.conj) := by
        rw [hq_eq, conj_add, conj_mul, conj_mul, conj_ofInt]
        have hc1 : r1 * u * ofInt d * r2.conj = ofInt d * (r1 * u * r2.conj) := by
          rw [mul_ofInt, mul_assoc]
        have hc2 : r2 * ofInt d * u.conj * r1.conj = ofInt d * (r2 * u.conj * r1.conj) := by
          rw [mul_ofInt r2, mul_assoc, mul_assoc]
        have hc3 : r2 * ofInt d * ofInt d * r2.conj = ofInt ((d : ℤ) * d) * (r2 * r2.conj) := by
          rw [mul_ofInt r2, mul_assoc, mul_ofInt, ← mul_assoc (ofInt d), ofInt_mul_ofInt, mul_assoc]
        calc (r1 * u + r2 * ofInt d) * (u.conj * r1.conj + ofInt d * r2.conj)
            = r1 * u * u.conj * r1.conj + r1 * u * ofInt d * r2.conj +
              r2 * ofInt d * u.conj * r1.conj + r2 * ofInt d * ofInt d * r2.conj := by noncomm_ring
          _ = _ := by rw [hc1, hc2, hc3, mul_add]; noncomm_ring
      rw [mul_conj_self, mul_conj_self, mul_conj_self, mul_conj_self] at hsum
      have ht1 : r1 * ofInt u.norm * r1.conj = ofInt ((u.norm : ℤ) * r1.norm) := by
        rw [mul_ofInt, mul_assoc, mul_conj_self, ofInt_mul_ofInt]
      rw [ht1] at hsum
      have ha := congrArg Hurwitz.a hsum
      simp only [Add.add, ofInt_mul] at ha
      change 2 * (q.norm : ℤ) = 2 * ((u.norm : ℤ) * (r1.norm : ℤ)) +
        (d : ℤ) * (r1 * u * r2.conj + r2 * u.conj * r1.conj).a +
        ((d : ℤ) * (d : ℤ)) * (2 * (r2.norm : ℤ)) at ha
      obtain ⟨t, ht⟩ := hd_dvd_nu
      have h2d : (d : ℤ) ∣ 2 * (q.norm : ℤ) := by
        refine ⟨2 * t * r1.norm + (r1 * u * r2.conj + r2 * u.conj * r1.conj).a +
          2 * d * r2.norm, ?_⟩
        rw [ht] at ha; push_cast at ha; linarith
      have hcop : IsCoprime (d : ℤ) 2 := by
        rw [← Int.gcd_eq_one_iff_coprime]
        have : Nat.gcd d 2 = 1 := Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.mpr hodd)
        simpa using this
      exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left h2d)
    -- Show q.norm = d
    have hqn : q.norm = d := by
      obtain ⟨k, hk⟩ := hd_dvd_qn
      have hns : s2.norm * k = d := by
        have := congrArg norm hd_eq
        rw [norm_ofInt, Int.natAbs_natCast, norm_mul, hk] at this
        exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
      have hks : q = ofInt k * s2.conj := by
        have h1 : ofInt s2.norm * q = ofInt d * s2.conj := by
          calc ofInt s2.norm * q = (s2.conj * s2) * q := by rw [conj_mul_self]
            _ = s2.conj * (s2 * q) := mul_assoc _ _ _
            _ = s2.conj * ofInt d := by rw [← hd_eq]
            _ = ofInt d * s2.conj := mul_ofInt _ _
        have hsn_ne0 : (s2.norm : ℤ) ≠ 0 := by
          intro h0; have : s2.norm = 0 := Int.natCast_eq_zero.mp h0
          rw [this, zero_mul] at hns; omega
        apply ofInt_cancel hsn_ne0
        rw [h1, ← mul_assoc, ofInt_mul_ofInt]
        have : (s2.norm : ℤ) * (k : ℤ) = (d : ℤ) := by exact_mod_cast hns
        rw [this]
      have hu_k : u = ofInt k * (s1 * s2.conj) := by
        rw [hu_eq, hks, ← mul_assoc, mul_ofInt s1, mul_assoc]
      rw [ofInt_mul] at hu_k
      have hc := congrArg Hurwitz.c hu_k
      change 2 * 1 = (k : ℤ) * (s1 * s2.conj).c at hc
      have hk_dvd_2 : k ∣ 2 := Int.natCast_dvd_natCast.mp ⟨(s1 * s2.conj).c, by linarith⟩
      have hk_odd : Odd k := hodd.of_dvd_nat ⟨s2.norm, by linarith⟩
      have hk1 : k = 1 := by
        have := Nat.le_of_dvd (by norm_num) hk_dvd_2
        rcases hk_odd with ⟨m, hm⟩; omega
      rw [hk, hk1, mul_one]
    -- Show phi q is primitive
    have hprim : IsPrimTriple (phi q) := by
      have hne0 : phi q ≠ (0, 0, 0) := by
        intro h0
        have := phi_sq_sum q; rw [h0, hqn] at this
        have : d = 0 := by nlinarith
        omega
      rw [isPrimTriple_iff_no_prime_dvd _ hne0]
      intro pr hpr ⟨h1, h2, h3⟩
      have hpr_dvd_d : pr ∣ d := by
        have hsq := phi_sq_sum q
        rw [hqn] at hsq
        obtain ⟨x1, hx1⟩ := h1; obtain ⟨y1, hy1⟩ := h2; obtain ⟨z1, hz1⟩ := h3
        have : (pr : ℤ) ∣ (d : ℤ) ^ 2 := ⟨(pr : ℤ) * (x1 ^ 2 + y1 ^ 2 + z1 ^ 2), by
          rw [← hsq, hx1, hy1, hz1]; ring⟩
        exact hpr.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp this)
      have hpr_odd : Odd pr := hodd.of_dvd_nat hpr_dvd_d
      obtain ⟨x1, hx1⟩ := h1; obtain ⟨y1, hy1⟩ := h2; obtain ⟨z1, hz1⟩ := h3
      have hphi_div : q * iH * q.conj = ofInt pr * lipschitz 0 x1 y1 z1 := by
        rw [phi_spec q, ofInt_mul]
        exact ext (by simp [lipschitz])
          (by change 2 * (phi q).1 = (pr : ℤ) * (2 * x1); rw [hx1]; ring)
          (by change 2 * (phi q).2.1 = (pr : ℤ) * (2 * y1); rw [hy1]; ring)
          (by change 2 * (phi q).2.2 = (pr : ℤ) * (2 * z1); rw [hz1]; ring)
      have hu_div : u * iH * u.conj = ofInt pr * (s1 * lipschitz 0 x1 y1 z1 * s1.conj) := by
        calc u * iH * u.conj = (s1 * q) * iH * (q.conj * s1.conj) := by rw [hu_eq, conj_mul]
          _ = s1 * (q * iH * q.conj) * s1.conj := by noncomm_ring
          _ = s1 * (ofInt pr * lipschitz 0 x1 y1 z1) * s1.conj := by rw [hphi_div]
          _ = ofInt pr * (s1 * lipschitz 0 x1 y1 z1 * s1.conj) := by
              rw [← mul_assoc s1, mul_ofInt s1]; noncomm_ring
      have hu_b : (u * iH * u.conj).b = 2 * ((p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 - 1) := by
        have h1 := two_mul_b (u * iH) u.conj
        have hia := two_mul_a u iH; have hib := two_mul_b u iH
        have hic := two_mul_c u iH; have hid := two_mul_d u iH
        have hia' : (u * iH).a = -u.b := by
          change 2 * (u * iH).a = u.a * 0 - u.b * 2 - u.c * 0 - u.d * 0 at hia; omega
        have hib' : (u * iH).b = u.a := by
          change 2 * (u * iH).b = u.a * 2 + u.b * 0 + u.c * 0 - u.d * 0 at hib; omega
        have hic' : (u * iH).c = u.d := by
          change 2 * (u * iH).c = u.a * 0 - u.b * 0 + u.c * 0 + u.d * 2 at hic; omega
        have hid' : (u * iH).d = -u.c := by
          change 2 * (u * iH).d = u.a * 0 + u.b * 0 - u.c * 2 + u.d * 0 at hid; omega
        rw [hia', hib', hic', hid'] at h1
        change 2 * (u * iH * u.conj).b =
          -(2 * (p.2.val : ℤ)) * (-(2 * (p.2.val : ℤ))) +
          (2 * (p.1.val : ℤ)) * (2 * (p.1.val : ℤ)) +
          0 * (-0) - (-(2 * 1)) * (-(2 * 1)) at h1
        linarith
      rw [ofInt_mul] at hu_div
      have hb := congrArg Hurwitz.b hu_div
      rw [hu_b] at hb
      have hpr_dvd_minus : (pr : ℤ) ∣ 2 * ((p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 - 1) :=
        ⟨(s1 * lipschitz 0 x1 y1 z1 * s1.conj).b, hb⟩
      have hpr_dvd_plus : (pr : ℤ) ∣ (p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 + 1 := by
        have h1 : (((p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 + 1 : ℤ) : ZMod d) = 0 := by
          push_cast; simpa [ZMod.natCast_zmod_val] using hpeq
        exact (Int.natCast_dvd_natCast.mpr hpr_dvd_d).trans
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp h1)
      have hpr_dvd_4 : (pr : ℤ) ∣ 4 := by
        obtain ⟨t1, ht1⟩ := hpr_dvd_minus
        obtain ⟨t2, ht2⟩ := hpr_dvd_plus
        exact ⟨2 * t2 - t1, by linarith⟩
      have := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hpr_dvd_4)
      have := hpr.two_le
      rcases hpr_odd with ⟨m, hm⟩; omega
    exact ⟨q, hqn, hprim, ⟨s1, hu_eq⟩, ⟨s2, hd_eq⟩, ⟨r1, r2, hq_eq⟩⟩
  -- Pick a canonical q(p) for each p ∈ Sset d
  choose qf hqf_norm hqf_prim hqf_u hqf_d hqf_comb using hq_exists
  -- Define F : Sset d × units24 → Tset d
  let dom : Finset ((ZMod d × ZMod d) × Hurwitz) := Sset d ×ˢ units24
  let F : ((ZMod d × ZMod d) × Hurwitz) → (ℤ × ℤ × ℤ) :=
    fun x => if h : x.1 ∈ Sset d then phi (x.2 * qf x.1 h) else (0, 0, 0)
  -- Helper: phi (ε * q) is primitive when ε ∈ units24 and phi q is primitive
  have hprim_unit : ∀ (ε q : Hurwitz), ε.norm = 1 → q.norm = d → IsPrimTriple (phi q) →
      IsPrimTriple (phi (ε * q)) := by
    intro ε q hε hqn hpr
    have hne0 : phi (ε * q) ≠ (0, 0, 0) := by
      intro h0; have := phi_sq_sum (ε * q); rw [h0, norm_mul, hε, hqn] at this
      have : d = 0 := by nlinarith
      omega
    rw [isPrimTriple_iff_no_prime_dvd _ hne0]
    intro pr hpr_p ⟨h1, h2, h3⟩
    obtain ⟨x1, hx1⟩ := h1; obtain ⟨y1, hy1⟩ := h2; obtain ⟨z1, hz1⟩ := h3
    have hdiv : (ε * q) * iH * (ε * q).conj = ofInt pr * lipschitz 0 x1 y1 z1 := by
      rw [phi_spec (ε * q), ofInt_mul]
      exact ext (by simp [lipschitz])
        (by change 2 * (phi (ε * q)).1 = (pr : ℤ) * (2 * x1); rw [hx1]; ring)
        (by change 2 * (phi (ε * q)).2.1 = (pr : ℤ) * (2 * y1); rw [hy1]; ring)
        (by change 2 * (phi (ε * q)).2.2 = (pr : ℤ) * (2 * z1); rw [hz1]; ring)
    have hq_div : q * iH * q.conj = ofInt pr * (ε.conj * lipschitz 0 x1 y1 z1 * ε) := by
      calc q * iH * q.conj = (ε.conj * ε) * q * iH * q.conj * (ε.conj * ε) := by
            rw [conj_mul_self, hε, Nat.cast_one, ofInt_one, one_mul, mul_one]
        _ = ε.conj * ((ε * q) * iH * (ε * q).conj) * ε := by rw [conj_mul]; noncomm_ring
        _ = ε.conj * (ofInt pr * lipschitz 0 x1 y1 z1) * ε := by rw [hdiv]
        _ = ofInt pr * (ε.conj * lipschitz 0 x1 y1 z1 * ε) := by
            rw [← mul_assoc ε.conj, mul_ofInt ε.conj]; noncomm_ring
    rw [phi_spec q, ofInt_mul] at hq_div
    have hb := congrArg Hurwitz.b hq_div
    have hc := congrArg Hurwitz.c hq_div
    have hd' := congrArg Hurwitz.d hq_div
    change 2 * (phi q).1 = (pr : ℤ) * _ at hb
    change 2 * (phi q).2.1 = (pr : ℤ) * _ at hc
    change 2 * (phi q).2.2 = (pr : ℤ) * _ at hd'
    have hpr_dvd_d : pr ∣ d := by
      have hsq := phi_sq_sum (ε * q)
      rw [norm_mul, hε, hqn, one_mul] at hsq
      have : (pr : ℤ) ∣ (d : ℤ) ^ 2 := ⟨(pr : ℤ) * (x1 ^ 2 + y1 ^ 2 + z1 ^ 2), by
        rw [← hsq, hx1, hy1, hz1]; ring⟩
      exact hpr_p.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp this)
    have hpr_odd : Odd pr := hodd.of_dvd_nat hpr_dvd_d
    have hcop : IsCoprime (pr : ℤ) 2 := by
      rw [← Int.gcd_eq_one_iff_coprime]
      have : Nat.gcd pr 2 = 1 := Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.mpr hpr_odd)
      simpa using this
    have hne0' : phi q ≠ (0, 0, 0) := by
      intro h0; have := phi_sq_sum q; rw [h0, hqn] at this
      have : d = 0 := by nlinarith
      omega
    exact (isPrimTriple_iff_no_prime_dvd _ hne0').mp hpr pr hpr_p
      ⟨hcop.dvd_of_dvd_mul_left ⟨_, hb⟩, hcop.dvd_of_dvd_mul_left ⟨_, hc⟩,
       hcop.dvd_of_dvd_mul_left ⟨_, hd'⟩⟩
  -- Key helper: every w with w.norm = d and IsPrimTriple (phi w) is uniquely ε * qf p for (p, ε) ∈ dom
  have hrep_unique : ∀ w : Hurwitz, w.norm = d → IsPrimTriple (phi w) →
      ∃! x : (ZMod d × ZMod d) × Hurwitz, x ∈ dom ∧
        ∃ hp : x.1 ∈ Sset d, x.2 * qf x.1 hp = w := by
    intro w hw_norm hw_prim
    obtain ⟨a, b, hab_eq, hab_mem⟩ := exists_ab_mem_leftIdeal (hw_norm ▸ hodd) hw_prim
    have hp_mem : (a, b) ∈ Sset d := by simpa [Sset] using hab_eq
    obtain ⟨r1, r2, hr12⟩ := hqf_comb (a, b) hp_mem
    have hd_mem_w : ofInt d ∈ leftIdeal w := ⟨w.conj, by rw [conj_mul_self, hw_norm]⟩
    have hmul_left : ∀ (c z : Hurwitz), z ∈ leftIdeal w → c * z ∈ leftIdeal w := by
      rintro c _ ⟨y, rfl⟩; exact ⟨c * y, mul_assoc c y w⟩
    have hqf_in_w : qf (a, b) hp_mem ∈ leftIdeal w := by
      rw [hr12]
      exact (leftIdeal w).add_mem (hmul_left r1 _ hab_mem) (hmul_left r2 _ hd_mem_w)
    rcases hqf_in_w with ⟨u, hu⟩
    have hu_norm : u.norm = 1 := by
      have h1 := congrArg norm hu
      rw [hqf_norm (a, b) hp_mem, norm_mul, hw_norm] at h1
      nlinarith
    have hε_mem : u.conj ∈ units24 := (mem_units24_iff u.conj).mpr (by rw [norm_conj, hu_norm])
    have hw_eq : u.conj * qf (a, b) hp_mem = w := by
      rw [hu, ← mul_assoc, conj_mul_self, hu_norm, Nat.cast_one, ofInt_one, one_mul]
    refine ⟨((a, b), u.conj), ⟨Finset.mem_product.mpr ⟨hp_mem, hε_mem⟩, hp_mem, hw_eq⟩, ?_⟩
    rintro ⟨p', ε'⟩ ⟨hdom', hp', heq'⟩
    have hp_eq : p' = (a, b) := by
      have hε'_norm : ε'.norm = 1 := (mem_units24_iff ε').mp (Finset.mem_product.mp hdom').2
      have hqf'_in_w : qf p' hp' ∈ leftIdeal w := by
        refine ⟨ε'.conj, ?_⟩
        rw [← heq', ← mul_assoc, conj_mul_self, hε'_norm, Nat.cast_one, ofInt_one, one_mul]
      have hu'_in_w : lipschitz p'.1.val p'.2.val 1 0 ∈ leftIdeal w := by
        rcases hqf_u p' hp' with ⟨s, hs⟩
        rw [hs]
        exact hmul_left s _ hqf'_in_w
      have hdiff : lipschitz ((p'.1.val : ℤ) - a.val) ((p'.2.val : ℤ) - b.val) 0 0 ∈ leftIdeal w := by
        have h1 := (leftIdeal w).sub_mem hu'_in_w hab_mem
        have h2 : lipschitz p'.1.val p'.2.val 1 0 - lipschitz a.val b.val 1 0 =
            lipschitz ((p'.1.val : ℤ) - a.val) ((p'.2.val : ℤ) - b.val) 0 0 :=
          ext (by change 2 * (p'.1.val : ℤ) - 2 * a.val = 2 * ((p'.1.val : ℤ) - a.val); ring)
            (by change 2 * (p'.2.val : ℤ) - 2 * b.val = 2 * ((p'.2.val : ℤ) - b.val); ring)
            (by change 2 * 1 - 2 * 1 = 0; ring) rfl
        rwa [h2] at h1
      rcases hdiff with ⟨r, hr⟩
      have hdvd := dvd_of_gaussian_mem_left_ideal (hw_norm ▸ hodd) hw_prim hr
      rw [hw_norm] at hdvd
      have h1 : p'.1 = a := by
        have : ((p'.1.val : ℤ) - a.val : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd.1
        push_cast at this
        simpa [ZMod.natCast_zmod_val] using sub_eq_zero.mp this
      have h2 : p'.2 = b := by
        have : ((p'.2.val : ℤ) - b.val : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd.2
        push_cast at this
        simpa [ZMod.natCast_zmod_val] using sub_eq_zero.mp this
      exact Prod.ext h1 h2
    subst hp_eq
    have hq_ne0 : qf p' hp' ≠ 0 := fun h0 => by
      have := hqf_norm p' hp'; rw [h0, norm_zero] at this; omega
    have hε_eq : ε' = u.conj := mul_right_cancel₀ hq_ne0 (heq'.trans hw_eq.symm)
    exact Prod.ext rfl hε_eq
  -- Show F maps dom into Tset d
  have hF_maps : ∀ x ∈ dom, F x ∈ Tset d := by
    intro x hx
    have hp : x.1 ∈ Sset d := (Finset.mem_product.mp hx).1
    have hε : x.2.norm = 1 := (mem_units24_iff x.2).mp (Finset.mem_product.mp hx).2
    have hFx : F x = phi (x.2 * qf x.1 hp) := dif_pos hp
    rw [hFx, mem_Tset_iff]
    refine ⟨?_, hprim_unit x.2 (qf x.1 hp) hε (hqf_norm x.1 hp) (hqf_prim x.1 hp)⟩
    have hsq := phi_sq_sum (x.2 * qf x.1 hp)
    rw [norm_mul, hε, hqf_norm x.1 hp, one_mul] at hsq
    exact hsq
  -- Show every fiber over v ∈ Tset d has cardinality EXACTLY 4
  have hfiber_card : ∀ v ∈ Tset d, (dom.filter (fun x => F x = v)).card = 4 := by
    intro v hv
    rw [mem_Tset_iff] at hv
    obtain ⟨w0, hw0_norm, hw0_phi⟩ := exists_phi_eq hodd hd1 hv.1 hv.2
    -- Define the 4 distinct quaternions w0 * u for u ∈ {1, -1, iH, -iH}
    let u4f : Fin 4 → Hurwitz
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -1
      | ⟨2, _⟩ => iH
      | ⟨3, _⟩ => -iH
    have hu4f_inj : Function.Injective u4f := by
      intro a b h
      fin_cases a <;> fin_cases b <;> first | rfl | (
        exfalso; have ha := congrArg Hurwitz.a h; have hb := congrArg Hurwitz.b h
        norm_num [u4f, One.one, ofInt, iH, lipschitz] at ha hb)
    have hU4_prop : ∀ j : Fin 4, (w0 * u4f j).norm = d ∧ phi (w0 * u4f j) = v := by
      intro j
      have hcomm_i : u4f j * iH * (u4f j).conj = iH := by
        fin_cases j
        · simp [u4f, conj_ofInt, One.one, ofInt_one]
        · rw [show u4f ⟨1, by omega⟩ = -1 from rfl, conj_neg,
            show (1 : Hurwitz).conj = 1 from conj_ofInt 1]; noncomm_ring
        · rw [show u4f ⟨2, by omega⟩ = iH from rfl, conj_iH, mul_neg, iH_mul_iH,
            ofInt_neg, neg_mul, neg_neg, ofInt_one, one_mul]
        · rw [show u4f ⟨3, by omega⟩ = -iH from rfl, conj_neg, conj_iH, neg_neg,
            neg_mul, iH_mul_iH, ofInt_neg, neg_neg, ofInt_one, one_mul]
      have hu_norm : (u4f j).norm = 1 := by
        fin_cases j
        · exact norm_one
        · have h := four_mul_norm (-1 : Hurwitz)
          change 4 * ((-1 : Hurwitz).norm : ℤ) = (-2) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 at h; omega
        · exact norm_iH
        · have h := four_mul_norm (-iH)
          change 4 * ((-iH).norm : ℤ) = 0 ^ 2 + (-2) ^ 2 + 0 ^ 2 + 0 ^ 2 at h; omega
      refine ⟨by rw [norm_mul, hw0_norm, hu_norm, mul_one], ?_⟩
      have hspec : (w0 * u4f j) * iH * (w0 * u4f j).conj = w0 * iH * w0.conj := by
        calc (w0 * u4f j) * iH * (w0 * u4f j).conj
            = w0 * (u4f j * iH * (u4f j).conj) * w0.conj := by rw [conj_mul]; noncomm_ring
          _ = w0 * iH * w0.conj := by rw [hcomm_i]
      rw [phi_spec (w0 * u4f j), phi_spec w0] at hspec
      have hb := congrArg Hurwitz.b hspec
      have hc := congrArg Hurwitz.c hspec
      have hd' := congrArg Hurwitz.d hspec
      change 2 * (phi (w0 * u4f j)).1 = 2 * (phi w0).1 at hb
      change 2 * (phi (w0 * u4f j)).2.1 = 2 * (phi w0).2.1 at hc
      change 2 * (phi (w0 * u4f j)).2.2 = 2 * (phi w0).2.2 at hd'
      rw [← hw0_phi]
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    -- Construct bijection between Fin 4 and dom.filter (fun x => F x = v)
    have hfib_eq : dom.filter (fun x => F x = v) =
        Finset.univ.image (fun j : Fin 4 =>
          Classical.choose (hrep_unique (w0 * u4f j) (hU4_prop j).1
            ((hU4_prop j).2.symm ▸ hv.2))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx_dom, hFx⟩
        have hp : x.1 ∈ Sset d := (Finset.mem_product.mp hx_dom).1
        have hε : x.2.norm = 1 := (mem_units24_iff x.2).mp (Finset.mem_product.mp hx_dom).2
        have hFx' : phi (x.2 * qf x.1 hp) = v := by simpa [F, hp] using hFx
        have hw_norm : (x.2 * qf x.1 hp).norm = d := by rw [norm_mul, hε, hqf_norm x.1 hp, one_mul]
        have hu_cases := phi_eq_imp_right_unit (hw_norm.trans hw0_norm.symm) (hw_norm ▸ hodd)
          (hFx'.symm ▸ hv.2) (hFx'.trans hw0_phi.symm)
        have hex_u : ∃ j : Fin 4, x.2 * qf x.1 hp = w0 * u4f j := by
          rcases hu_cases with h | h | h | h
          · exact ⟨⟨0, by omega⟩, by simpa [u4f] using h⟩
          · exact ⟨⟨1, by omega⟩, h⟩
          · exact ⟨⟨2, by omega⟩, h⟩
          · exact ⟨⟨3, by omega⟩, h⟩
        obtain ⟨j, heq⟩ := hex_u
        refine ⟨j, ?_⟩
        have huniq := Classical.choose_spec (hrep_unique (w0 * u4f j) (hU4_prop j).1
          ((hU4_prop j).2.symm ▸ hv.2))
        exact (huniq.2 x ⟨hx_dom, hp, heq⟩).symm
      · rintro ⟨j, rfl⟩
        have hspec := (Classical.choose_spec (hrep_unique (w0 * u4f j) (hU4_prop j).1
          ((hU4_prop j).2.symm ▸ hv.2))).1
        refine ⟨hspec.1, ?_⟩
        obtain ⟨hp, heq⟩ := hspec.2
        rw [show F _ = phi (_ * qf _ hp) from dif_pos hp, heq, (hU4_prop j).2]
    rw [hfib_eq, Finset.card_image_of_injective]
    · exact Finset.card_fin 4
    · intro j1 j2 heq
      have h1 := (Classical.choose_spec (hrep_unique (w0 * u4f j1) (hU4_prop j1).1
        ((hU4_prop j1).2.symm ▸ hv.2))).1.2
      have h2 := (Classical.choose_spec (hrep_unique (w0 * u4f j2) (hU4_prop j2).1
        ((hU4_prop j2).2.symm ▸ hv.2))).1.2
      have hw0_ne0 : w0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw0_norm; omega
      have hprod_eq : w0 * u4f j1 = w0 * u4f j2 := by
        generalize Classical.choose (hrep_unique (w0 * u4f j1) (hU4_prop j1).1
          ((hU4_prop j1).2.symm ▸ hv.2)) = x1 at h1 heq
        generalize Classical.choose (hrep_unique (w0 * u4f j2) (hU4_prop j2).1
          ((hU4_prop j2).2.symm ▸ hv.2)) = x2 at h2 heq
        subst heq
        obtain ⟨hp1, heq1⟩ := h1
        obtain ⟨hp2, heq2⟩ := h2
        rw [← heq1, ← heq2]
      exact hu4f_inj (mul_left_cancel₀ hw0_ne0 hprod_eq)
  -- Double counting: 24 * |Sset d| = |dom| = ∑ v ∈ Tset d, 4 = 4 * |Tset d|
  have hdouble : dom.card = ∑ v ∈ Tset d, (dom.filter (fun x => F x = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hF_maps]
  have hsum : ∑ v ∈ Tset d, (dom.filter (fun x => F x = v)).card = 4 * (Tset d).card := by
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdom : dom.card = 24 * (Sset d).card := by
    rw [Finset.card_product, units24_card, mul_comm]
  omega

end Hurwitz

end OMA.A097267Proof
