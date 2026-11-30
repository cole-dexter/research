import OMAStatements.S_mo_217995

/-! Disproof of Question 1 of MathOverflow 217995: a NON-constant periodic sequence (period 5).
Numerically r = 0.48293, 1.41966, 1.46313, 1.21577, 0.81996, repeated; r0 r1 r2 r3 r4 = 1.
Existence is certified by a Newton-type contraction: with e(x,y,z) = y^3 z - y^5/2 - y + x^2/2,
the cyclic system E_j(v) = e(v_j, v_(j+1), v_(j+2)) = 0 on Fin 5 has an exact root within
10^-10 of the rational point c, since T v = v - M E(v) (M an approximate inverse Jacobian)
contracts the closed sup-ball around c into itself (Banach fixed point theorem). -/

namespace MO217995Aux

lemma prod3 (u1 u2 u3 c1 c2 c3 ε : ℝ) (h1 : |u1| ≤ 2) (h2 : |u2| ≤ 2) (h3 : |u3| ≤ 2)
    (k1 : |c1| ≤ 2) (k2 : |c2| ≤ 2) (k3 : |c3| ≤ 2)
    (d1 : |u1 - c1| ≤ ε) (d2 : |u2 - c2| ≤ ε) (d3 : |u3 - c3| ≤ ε) :
    |u1 * u2 * u3 - c1 * c2 * c3| ≤ 12 * ε := by
  have e : u1 * u2 * u3 - c1 * c2 * c3 =
      (u1 - c1) * (u2 * u3) + c1 * ((u2 - c2) * u3) + c1 * c2 * (u3 - c3) := by ring
  rw [e]
  have a1 : |(u1 - c1) * (u2 * u3)| ≤ ε * 4 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul d1 (by nlinarith [abs_nonneg u2, abs_nonneg u3]) (by positivity)
      ((abs_nonneg _).trans d1)
  have a2 : |c1 * ((u2 - c2) * u3)| ≤ 2 * (ε * 2) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul k1 (mul_le_mul d2 h3 (abs_nonneg _) ((abs_nonneg _).trans d2))
      (by positivity) (by norm_num)
  have a3 : |c1 * c2 * (u3 - c3)| ≤ 2 * 2 * ε := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul k1 k2 (abs_nonneg _) (by norm_num)) d3 (abs_nonneg _)
      (by norm_num)
  calc _ ≤ |(u1 - c1) * (u2 * u3)| + |c1 * ((u2 - c2) * u3)| + |c1 * c2 * (u3 - c3)| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

lemma prod4 (u1 u2 u3 u4 c ε : ℝ) (h1 : |u1| ≤ 2) (h2 : |u2| ≤ 2) (h3 : |u3| ≤ 2)
    (h4 : |u4| ≤ 2) (k : |c| ≤ 2)
    (d1 : |u1 - c| ≤ ε) (d2 : |u2 - c| ≤ ε) (d3 : |u3 - c| ≤ ε) (d4 : |u4 - c| ≤ ε) :
    |u1 * u2 * u3 * u4 - c * c * c * c| ≤ 32 * ε := by
  have e : u1 * u2 * u3 * u4 - c * c * c * c =
      (u1 * u2 * u3 - c * c * c) * u4 + c * c * c * (u4 - c) := by ring
  rw [e]
  have p := prod3 u1 u2 u3 c c c ε h1 h2 h3 k k k d1 d2 d3
  have hε : 0 ≤ ε := (abs_nonneg _).trans d1
  have a1 : |(u1 * u2 * u3 - c * c * c) * u4| ≤ 12 * ε * 2 := by
    rw [abs_mul]; exact mul_le_mul p h4 (abs_nonneg _) (by positivity)
  have a2 : |c * c * c * (u4 - c)| ≤ 2 * 2 * 2 * ε := by
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul k k (abs_nonneg _) (by norm_num)) k (abs_nonneg _)
      (by norm_num)) d4 (abs_nonneg _) (by norm_num)
  calc _ ≤ |(u1 * u2 * u3 - c * c * c) * u4| + |c * c * c * (u4 - c)| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The polynomial form of the recurrence: e x y z = 0 iff z = y^2/2 + (y - x^2/2)/y^3. -/
noncomputable def e (x y z : ℝ) : ℝ := y ^ 3 * z - y ^ 5 / 2 - y + x ^ 2 / 2

/-- Second-order remainder of e at a center. -/
lemma erem (x y z x' y' z' cx cy cz ε δ : ℝ)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hz : |z| ≤ 2) (hx' : |x'| ≤ 2) (hy' : |y'| ≤ 2)
    (hz' : |z'| ≤ 2) (kx : |cx| ≤ 2) (ky : |cy| ≤ 2) (kz : |cz| ≤ 2)
    (dx : |x - cx| ≤ ε) (dy : |y - cy| ≤ ε) (dz : |z - cz| ≤ ε)
    (dx' : |x' - cx| ≤ ε) (dy' : |y' - cy| ≤ ε) (dz' : |z' - cz| ≤ ε)
    (ex : |x - x'| ≤ δ) (ey : |y - y'| ≤ δ) (ez : |z - z'| ≤ δ) :
    |e x y z - e x' y' z' - (cx * (x - x') + (3 * cy ^ 2 * cz - 5 / 2 * cy ^ 4 - 1) * (y - y')
      + cy ^ 3 * (z - z'))| ≤ 200 * ε * δ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans dx
  have hδ : 0 ≤ δ := (abs_nonneg _).trans ex
  set B0 := (x + x' - 2 * cx) / 2
  set B1 := (y * y * z - cy * cy * cz) + (y * y' * z - cy * cy * cz) + (y' * y' * z - cy * cy * cz)
  set B2 := (y * y * y * y - cy * cy * cy * cy) + (y * y * y * y' - cy * cy * cy * cy) +
    (y * y * y' * y' - cy * cy * cy * cy) + (y * y' * y' * y' - cy * cy * cy * cy) +
    (y' * y' * y' * y' - cy * cy * cy * cy)
  set B3 := y' * y' * y' - cy * cy * cy
  have iden : e x y z - e x' y' z' - (cx * (x - x') + (3 * cy ^ 2 * cz - 5 / 2 * cy ^ 4 - 1) * (y - y')
      + cy ^ 3 * (z - z')) = (x - x') * B0 + (y - y') * (B1 - B2 / 2) + (z - z') * B3 := by
    simp only [B0, B1, B2, B3, e]; ring
  rw [iden]
  have b0 : |B0| ≤ ε := by
    have : B0 = ((x - cx) + (x' - cx)) / 2 := by simp only [B0]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := abs_add_le (x - cx) (x' - cx)
    linarith
  have b1 : |B1| ≤ 36 * ε := by
    have t1 := prod3 y y z cy cy cz ε hy hy hz ky ky kz dy dy dz
    have t2 := prod3 y y' z cy cy cz ε hy hy' hz ky ky kz dy dy' dz
    have t3 := prod3 y' y' z cy cy cz ε hy' hy' hz ky ky kz dy' dy' dz
    have := abs_add_three (y * y * z - cy * cy * cz) (y * y' * z - cy * cy * cz)
      (y' * y' * z - cy * cy * cz)
    simp only [B1]; linarith
  have b2 : |B2| ≤ 160 * ε := by
    have t1 := prod4 y y y y cy ε hy hy hy hy ky dy dy dy dy
    have t2 := prod4 y y y y' cy ε hy hy hy hy' ky dy dy dy dy'
    have t3 := prod4 y y y' y' cy ε hy hy hy' hy' ky dy dy dy' dy'
    have t4 := prod4 y y' y' y' cy ε hy hy' hy' hy' ky dy dy' dy' dy'
    have t5 := prod4 y' y' y' y' cy ε hy' hy' hy' hy' ky dy' dy' dy' dy'
    simp only [B2]
    have s1 := abs_add_le ((y * y * y * y - cy * cy * cy * cy) + (y * y * y * y' - cy * cy * cy * cy) +
      (y * y * y' * y' - cy * cy * cy * cy) + (y * y' * y' * y' - cy * cy * cy * cy))
      (y' * y' * y' * y' - cy * cy * cy * cy)
    have s2 := abs_add_le ((y * y * y * y - cy * cy * cy * cy) + (y * y * y * y' - cy * cy * cy * cy) +
      (y * y * y' * y' - cy * cy * cy * cy)) (y * y' * y' * y' - cy * cy * cy * cy)
    have s3 := abs_add_three (y * y * y * y - cy * cy * cy * cy) (y * y * y * y' - cy * cy * cy * cy)
      (y * y * y' * y' - cy * cy * cy * cy)
    linarith
  have b3 : |B3| ≤ 12 * ε := prod3 y' y' y' cy cy cy ε hy' hy' hy' ky ky ky dy' dy' dy'
  have b12 : |B1 - B2 / 2| ≤ 116 * ε := by
    have := abs_sub (B1) (B2 / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at this
    linarith
  have m0 : |(x - x') * B0| ≤ δ * ε := by
    rw [abs_mul]; exact mul_le_mul ex b0 (abs_nonneg _) hδ
  have m1 : |(y - y') * (B1 - B2 / 2)| ≤ δ * (116 * ε) := by
    rw [abs_mul]; exact mul_le_mul ey b12 (abs_nonneg _) hδ
  have m3 : |(z - z') * B3| ≤ δ * (12 * ε) := by
    rw [abs_mul]; exact mul_le_mul ez b3 (abs_nonneg _) hδ
  have := abs_add_three ((x - x') * B0) ((y - y') * (B1 - B2 / 2)) ((z - z') * B3)
  nlinarith [mul_nonneg hε hδ]


noncomputable def c : Fin 5 → ℝ := ![((12073341452140519909136969001 : ℝ) / 25000000000000000000000000000), ((70982849389293436771928890539 : ℝ) / 50000000000000000000000000000), ((1463129714694995327432483563239 : ℝ) / 1000000000000000000000000000000), ((1215772970531470849647601701001 : ℝ) / 1000000000000000000000000000000), ((163992422876472230506668175783 : ℝ) / 200000000000000000000000000000)]

noncomputable def Mm : Fin 5 → Fin 5 → ℝ := ![![((396148452638237 : ℝ) / 1250000000000000), ((577065060348191 : ℝ) / 1000000000000000), ((12138457381171911 : ℝ) / 10000000000000000), ((2669678610843423 : ℝ) / 2000000000000000), ((-972968630543991 : ℝ) / 1250000000000000)],
  ![((-3032712743037839 : ℝ) / 5000000000000000), ((-194826197227943 : ℝ) / 500000000000000), ((-519799110519647 : ℝ) / 10000000000000000), ((27594858828671 : ℝ) / 31250000000000), ((13588546398736569 : ℝ) / 10000000000000000)],
  ![((-386670015783489 : ℝ) / 2000000000000000), ((-4117638676231969 : ℝ) / 10000000000000000), ((-1234084057406437 : ℝ) / 5000000000000000), ((974222968814911 : ℝ) / 2000000000000000), ((3069184458018863 : ℝ) / 2500000000000000)],
  ![((-60238344306907 : ℝ) / 5000000000000000), ((-576473145561741 : ℝ) / 5000000000000000), ((-5484526842447 : ℝ) / 16000000000000), ((100866106984691 : ℝ) / 312500000000000), ((753938734079831 : ℝ) / 625000000000000)],
  ![((1384652128157611 : ℝ) / 10000000000000000), ((12315377461217 : ℝ) / 80000000000000), ((2183686403130573 : ℝ) / 10000000000000000), ((1109872678446631 : ℝ) / 10000000000000000), ((4487315070472819 : ℝ) / 5000000000000000)]]

noncomputable def Mi : Fin 5 → Fin 5 → ℝ := ![![((416681876267585117373618398515242499084885271967606769367969860000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297), ((-5975070052797251620214132933188135803086992228115960331288040670000000000000000 : ℝ) / 2588441720459109184941112093259827232647015648668920934294059279414570053209891), ((7406084528348651692026170776196585268601247317097078979072694085000000000000000 : ℝ) / 2588441720459109184941112093259827232647015648668920934294059279414570053209891), ((-954915632672660791968354677592423609241912853195000000000000000 : ℝ) / 2588441720459109184941112093259827232647015648668920934294059279414570053209891), ((204733183222736312249206233774693328238530138305000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297)],
  ![((82343244361607255801197079463655226663483666190000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297), ((1224899791975416753229619298347044088240632859432759404557250710000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297), ((-4011237641675530438083610418523429986624656782537616058972722935000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297), ((2702499534969714991633309601793259206640274235214656579177701585000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297), ((-349017099313580503766164336741847561438590430795000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297)],
  ![((16244128594006857346443713986330864699560312260000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297), ((-535316376646411032518047963972555568991244577920000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((11361677987879878562756241164067659481171612279594400090070383300000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((-21944889113311420244029626787985841533217279735241813440132764050000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((4651530173585391085544933846997749481513593093935000614011837800000000000000000 : ℝ) / 2588441720459109184941112093259827232647015648668920934294059279414570053209891)],
  ![((475662042508593602817101032582538623133919131065466613225818510000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297), ((632221411299910827253750832175901627243931665300000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((237462582569382013943780884534951507778620119890000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((9440872438590485580125947458336376868178763355882963423566340320000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((-2992269083509948435465180825741057920480340331261291170713055870000000000000000 : ℝ) / 2588441720459109184941112093259827232647015648668920934294059279414570053209891)],
  ![((-123111898155237735976297044617162090807145817551693529318258500000000000000000 : ℝ) / 862813906819703061647037364419942410882338549556306978098019759804856684403297), ((874625368241205634564399541267332428547928493576376311333549190000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((-239252886373707297087743101151236536814651487590000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((713109987045420190069926733591805739744229202080000000000000000 : ℝ) / 7765325161377327554823336279779481697941046946006762802882177838243710159629673), ((2122424146063167724773653461766736870840083695252115917898343830000000000000000 : ℝ) / 2588441720459109184941112093259827232647015648668920934294059279414570053209891)]]

noncomputable def ε0 : ℝ := 1 / 10 ^ 10

noncomputable def J (j k : Fin 5) : ℝ :=
  if k = j then c j
  else if k = j + 1 then 3 * c (j + 1) ^ 2 * c (j + 2) - 5 / 2 * c (j + 1) ^ 4 - 1
  else if k = j + 2 then c (j + 1) ^ 3 else 0

noncomputable def E (v : Fin 5 → ℝ) (j : Fin 5) : ℝ := e (v j) (v (j + 1)) (v (j + 2))

noncomputable def T (v : Fin 5 → ℝ) : Fin 5 → ℝ := fun i => v i - ∑ j, Mm i j * E v j

noncomputable def N (i k : Fin 5) : ℝ := (if i = k then 1 else 0) - ∑ j, Mm i j * J j k

lemma c_bd (i : Fin 5) : |c i| ≤ 3 / 2 := by
  fin_cases i <;> simp [c] <;> rw [abs_le] <;> constructor <;> norm_num

lemma c_lo (i : Fin 5) : 2 / 5 ≤ c i := by
  fin_cases i <;> simp [c] <;> norm_num

lemma N_bd (i k : Fin 5) : |N i k| ≤ 1 / 10 ^ 14 := by
  fin_cases i <;> fin_cases k <;>
    simp [N, J, Mm, c, Fin.sum_univ_five] <;> rw [abs_le] <;> constructor <;> norm_num

lemma M_bd (i j : Fin 5) : |Mm i j| ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp [Mm] <;> rw [abs_le] <;> constructor <;> norm_num

lemma Ec_bd (j : Fin 5) : |E c j| ≤ 1 / 10 ^ 28 := by
  fin_cases j <;> simp [E, e, c] <;> rw [abs_le] <;> constructor <;> norm_num

lemma MiM (k j : Fin 5) : ∑ i, Mi k i * Mm i j = if k = j then 1 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [Mi, Mm, Fin.sum_univ_five] <;> norm_num


lemma sumJ (j : Fin 5) (d : Fin 5 → ℝ) : ∑ k, J j k * d k = c j * d j +
    (3 * c (j + 1) ^ 2 * c (j + 2) - 5 / 2 * c (j + 1) ^ 4 - 1) * d (j + 1) +
    c (j + 1) ^ 3 * d (j + 2) := by
  fin_cases j <;> simp [J, Fin.sum_univ_five] <;> ring

lemma bd2 (u : Fin 5 → ℝ) (hu : ∀ i, |u i - c i| ≤ ε0) (i : Fin 5) : |u i| ≤ 2 := by
  have h1 := hu i
  have h2 := c_bd i
  have : |u i| ≤ |u i - c i| + |c i| := by
    have := abs_add_le (u i - c i) (c i); simpa using this
  have : ε0 ≤ 1 / 2 := by norm_num [ε0]
  linarith

lemma Ediff (v w : Fin 5 → ℝ) (δ : ℝ) (hv : ∀ i, |v i - c i| ≤ ε0) (hw : ∀ i, |w i - c i| ≤ ε0)
    (hd : ∀ i, |v i - w i| ≤ δ) (j : Fin 5) :
    |E v j - E w j - ∑ k, J j k * (v k - w k)| ≤ 200 * ε0 * δ := by
  rw [sumJ]
  unfold E
  have k2 : ∀ i, |c i| ≤ 2 := fun i => (c_bd i).trans (by norm_num)
  exact erem _ _ _ _ _ _ (c j) (c (j + 1)) (c (j + 2)) ε0 δ (bd2 v hv _) (bd2 v hv _)
    (bd2 v hv _) (bd2 w hw _) (bd2 w hw _) (bd2 w hw _) (k2 _) (k2 _) (k2 _)
    (hv _) (hv _) (hv _) (hw _) (hw _) (hw _) (hd _) (hd _) (hd _)

lemma sum5_bd (a b : Fin 5 → ℝ) (A B : ℝ) (ha : ∀ k, |a k| ≤ A) (hb : ∀ k, |b k| ≤ B) :
    |∑ k, a k * b k| ≤ 5 * (A * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have h : ∀ k, |a k * b k| ≤ A * B := fun k => by
    rw [abs_mul]; exact mul_le_mul (ha k) (hb k) (abs_nonneg _) ((abs_nonneg _).trans (ha k))
  calc |∑ k, a k * b k| ≤ ∑ k, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 5, A * B := Finset.sum_le_sum (fun k _ => h k)
    _ = 5 * (A * B) := by simp

lemma Tdiff (v w : Fin 5 → ℝ) (δ : ℝ) (hv : ∀ i, |v i - c i| ≤ ε0) (hw : ∀ i, |w i - c i| ≤ ε0)
    (hd : ∀ i, |v i - w i| ≤ δ) (i : Fin 5) : |T v i - T w i| ≤ δ / 2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd 0)
  have key : T v i - T w i = ∑ k, N i k * (v k - w k) -
      ∑ j, Mm i j * (E v j - E w j - ∑ k, J j k * (v k - w k)) := by
    simp only [T, N, Fin.sum_univ_five]
    fin_cases i <;> simp <;> ring
  rw [key]
  have b1 := sum5_bd (fun k => N i k) (fun k => v k - w k) (1 / 10 ^ 14) δ (N_bd i) hd
  have b2 := sum5_bd (fun j => Mm i j) (fun j => E v j - E w j - ∑ k, J j k * (v k - w k)) 2
    (200 * ε0 * δ) (M_bd i) (Ediff v w δ hv hw hd)
  have := abs_sub (∑ k, N i k * (v k - w k))
    (∑ j, Mm i j * (E v j - E w j - ∑ k, J j k * (v k - w k)))
  have hε : ε0 = 1 / 10 ^ 10 := rfl
  rw [hε] at b2
  nlinarith


lemma mem_ball (v : Fin 5 → ℝ) : v ∈ Metric.closedBall c ε0 ↔ ∀ i, |v i - c i| ≤ ε0 := by
  rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num [ε0])]
  simp [Real.dist_eq]

lemma maps : Set.MapsTo T (Metric.closedBall c ε0) (Metric.closedBall c ε0) := by
  intro v hv
  rw [mem_ball] at hv ⊢
  intro i
  have hc : ∀ i, |c i - c i| ≤ ε0 := fun i => by simp [ε0]
  have h1 := Tdiff v c ε0 hv hc hv i
  have h2 : T c i - c i = -∑ j, Mm i j * E c j := by simp [T]
  have h3 := sum5_bd (fun j => Mm i j) (fun j => E c j) 2 (1 / 10 ^ 28) (M_bd i) Ec_bd
  have h4 : |T v i - c i| ≤ |T v i - T c i| + |T c i - c i| := by
    have := abs_add_le (T v i - T c i) (T c i - c i); simpa using this
  rw [h2, abs_neg] at h4
  have : ε0 = 1 / 10 ^ 10 := rfl
  rw [this] at h1 ⊢
  linarith

lemma contr : ContractingWith (1 / 2) (maps.restrict T (Metric.closedBall c ε0)
    (Metric.closedBall c ε0)) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hx := (mem_ball x.1).1 x.2
  have hy := (mem_ball y.1).1 y.2
  show dist (T x.1) (T y.1) ≤ _ * dist x.1 y.1
  have hd : ∀ i, |x.1 i - y.1 i| ≤ dist x.1 y.1 := fun i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x.1 y.1 i
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  have := Tdiff x.1 y.1 (dist x.1 y.1) hx hy hd i
  push_cast
  linarith

lemma exists_root : ∃ v : Fin 5 → ℝ, (∀ i, |v i - c i| ≤ ε0) ∧ ∀ j, E v j = 0 := by
  have hcs : c ∈ Metric.closedBall c ε0 := Metric.mem_closedBall_self (by norm_num [ε0])
  obtain ⟨y, hys, hfix, -⟩ := contr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) maps hcs
    (edist_ne_top _ _)
  refine ⟨y, (mem_ball y).1 hys, ?_⟩
  have hME : ∀ i, ∑ j, Mm i j * E y j = 0 := by
    intro i
    have := congrFun hfix i
    simp only [T] at this
    linarith
  intro k
  have h0 : ∑ i, Mi k i * (∑ j, Mm i j * E y j) = 0 := by simp [hME]
  have h1 : ∑ i, Mi k i * (∑ j, Mm i j * E y j) = ∑ j, (∑ i, Mi k i * Mm i j) * E y j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [h1] at h0
  simp only [MiM] at h0
  simpa using h0

end MO217995Aux

open MO217995Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217995.main) := by
  intro h
  obtain ⟨y, hy, hE⟩ := exists_root
  let f : ℕ → Fin 5 := fun n => ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩
  have f1 : ∀ n, f (n + 1) = f n + 1 := fun n => by
    apply Fin.ext; simp only [f, Fin.val_add]; simp; try omega
  have f2 : ∀ n, f (n + 2) = f n + 2 := fun n => by
    apply Fin.ext; simp only [f, Fin.val_add]; simp; try omega
  have f5 : ∀ n, f (n + 5) = f n := fun n => by
    apply Fin.ext; simp only [f]; omega
  have ypos : ∀ i, 0 < y i := fun i => by
    have h1 := (abs_le.1 (hy i)).1
    have h2 := c_lo i
    have : ε0 = 1 / 10 ^ 10 := rfl
    linarith
  let r : ℕ → ℝ := fun n => y (f n)
  have hrec : ∀ i, r (i + 2) = r (i + 1) ^ 2 / 2 + (r (i + 1) - r i ^ 2 / 2) / r (i + 1) ^ 3 := by
    intro i
    have hj := hE (f i)
    simp only [E, e] at hj
    simp only [r, f1]
    have hy1 := ypos (f i + 1)
    have : (y (f i + 1) - y (f i) ^ 2 / 2) / y (f i + 1) ^ 3 =
        y (f i + 2) - y (f i + 1) ^ 2 / 2 := by
      rw [div_eq_iff (by positivity)]
      linear_combination -hj
    have h11 : f i + 1 + 1 = f i + 2 := by rw [add_assoc]; rfl
    rw [h11, this]; ring
  have b0 := abs_le.1 (hy 0)
  have b1 := abs_le.1 (hy 1)
  have hε : ε0 = 1 / 10 ^ 10 := rfl
  have e0 : r 0 = y 0 := rfl
  have e1 : r 1 = y 1 := rfl
  simp only [c, hε] at b0 b1
  norm_num at b0 b1
  have hr0 : 0 < r 0 := by rw [e0]; linarith
  have hr1 : r 0 ^ 2 / 2 < r 1 := by rw [e0, e1]; nlinarith
  have := h r hr0 hr1 hrec ⟨5, by norm_num, fun i => by simp only [r, f5]⟩ 0
  rw [e0] at this
  linarith
