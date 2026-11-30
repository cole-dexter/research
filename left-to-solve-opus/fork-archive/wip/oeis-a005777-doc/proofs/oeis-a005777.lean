import OMAStatements.S_oeis_a005777

/-! Formal proof of the generating function for A005777 conjectured by Kotesovec (2016).

Prior art: Whitehead, Four-discordant permutations, J. Austral. Math. Soc. Ser. A 28 (1979)
369-377, eq. (15), gives the bivariate rational generating function of the 4-discordant rook
polynomials, and the conjectured generating function follows from it by coefficient extraction.
This file is an independent formal proof, not a new mathematical result.

Method: the rows of a placement are encoded as letters (offset 0..3, or row skipped). A 16 state
automaton reads the word, so the count is a sum of matrix power entries. Those entries satisfy a
linear recurrence, checked on explicit Krylov tables. -/

namespace A5777
open OMA.S_oeis_a005777

abbrev St := Bool × Bool × Bool × Bool
abbrev Ltr := Option (Fin 4)

def step : St → Ltr → Option St
  | (_, b1, b2, r), none => if r then none else some (b1, b2, false, true)
  | (b0, b1, b2, r), some d =>
    if d = 0 then (if b0 then none else some (b1, b2, false, r))
    else if d = 1 then (if b1 then none else some (true, b2, false, r))
    else if d = 2 then (if b2 then none else some (b1, true, false, r))
    else some (b1, b2, true, r)

def enc (u : St) : ℕ := u.1.toNat + 2 * u.2.1.toNat + 4 * u.2.2.1.toNat + 8 * u.2.2.2.toNat

def dec (k : ℕ) : St := (k % 2 = 1, k / 2 % 2 = 1, k / 4 % 2 = 1, k / 8 % 2 = 1)

lemma dec_enc : ∀ u : St, dec (enc u) = u := by decide

lemma enc_lt : ∀ u : St, enc u < 16 := by decide

def toFun (y : List ℕ) : St → ℕ := fun u => y.getD (enc u) 0

def Lf (y : St → ℕ) : St → ℕ := fun u => ∑ a : Ltr, (step u a).elim 0 y

def Lv (y : List ℕ) : List ℕ :=
  (List.range 16).map (fun k => ∑ a : Ltr, (step (dec k) a).elim 0 (toFun y))

lemma Lf_toFun (y : List ℕ) : Lf (toFun y) = toFun (Lv y) := by
  funext u
  simp only [toFun, Lv, Lf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (enc_lt u), Option.map_some, Option.getD_some, dec_enc]

def tabFFF : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [3, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [7, 4, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [15, 8, 4, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [30, 15, 8, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [58, 28, 15, 0, 8, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [110, 52, 28, 0, 15, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [206, 96, 52, 0, 28, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [383, 177, 96, 0, 52, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [709, 326, 177, 0, 96, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [1309, 600, 326, 0, 177, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [2413, 1104, 600, 0, 326, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [4444, 2031, 1104, 0, 600, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [8180, 3736, 2031, 0, 1104, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [15052, 6872, 3736, 0, 2031, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [27692, 12640, 6872, 0, 3736, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [50941, 23249, 12640, 0, 6872, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [93703, 42762, 23249, 0, 12640, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]

def tabFFT : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0],
  [5, 4, 3, 2, 3, 2, 1, 0, 4, 2, 1, 0, 1, 0, 0, 0],
  [19, 14, 10, 6, 7, 4, 2, 0, 8, 4, 2, 0, 1, 0, 0, 0],
  [58, 39, 28, 14, 20, 10, 6, 0, 15, 7, 4, 0, 2, 0, 0, 0],
  [160, 102, 70, 31, 52, 24, 14, 0, 28, 13, 7, 0, 4, 0, 0, 0],
  [412, 252, 170, 68, 122, 52, 31, 0, 52, 24, 13, 0, 7, 0, 0, 0],
  [1008, 596, 396, 144, 282, 112, 68, 0, 96, 44, 24, 0, 13, 0, 0, 0],
  [2378, 1370, 896, 300, 632, 236, 144, 0, 177, 81, 44, 0, 24, 0, 0, 0],
  [5453, 3075, 1987, 617, 1384, 488, 300, 0, 326, 149, 81, 0, 44, 0, 0, 0],
  [12225, 6772, 4329, 1254, 2985, 998, 617, 0, 600, 274, 149, 0, 81, 0, 0, 0],
  [26911, 14686, 9298, 2526, 6349, 2020, 1254, 0, 1104, 504, 274, 0, 149, 0, 0, 0],
  [58348, 31437, 19736, 5050, 13352, 4054, 2526, 0, 2031, 927, 504, 0, 274, 0, 0, 0],
  [124904, 66556, 41468, 10031, 27816, 8080, 5050, 0, 3736, 1705, 927, 0, 504, 0, 0, 0],
  [264480, 139576, 86372, 19816, 57476, 16008, 10031, 0, 6872, 3136, 1705, 0, 927, 0, 0, 0],
  [554776, 290296, 178536, 38960, 117924, 31552, 19816, 0, 12640, 5768, 3136, 0, 1705, 0, 0, 0],
  [1154172, 599396, 366576, 76280, 240448, 61912, 38960, 0, 23249, 10609, 5768, 0, 3136, 0, 0, 0],
  [2383841, 1229669, 748197, 148801, 487584, 121008, 76280, 0, 42762, 19513, 10609, 0, 5768, 0, 0, 0]]

def tabFTF : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0],
  [2, 2, 2, 2, 0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 0],
  [9, 7, 6, 4, 5, 3, 2, 0, 6, 3, 2, 0, 1, 0, 0, 0],
  [33, 24, 17, 10, 14, 8, 4, 0, 12, 6, 3, 0, 2, 0, 0, 0],
  [100, 67, 48, 24, 34, 17, 10, 0, 23, 11, 6, 0, 3, 0, 0, 0],
  [272, 172, 119, 52, 88, 40, 24, 0, 43, 20, 11, 0, 6, 0, 0, 0],
  [694, 422, 284, 112, 206, 87, 52, 0, 80, 37, 20, 0, 11, 0, 0, 0],
  [1686, 992, 658, 236, 468, 184, 112, 0, 148, 68, 37, 0, 20, 0, 0, 0],
  [3952, 2266, 1480, 488, 1043, 385, 236, 0, 273, 125, 68, 0, 37, 0, 0, 0],
  [9014, 5062, 3264, 998, 2272, 792, 488, 0, 503, 230, 125, 0, 68, 0, 0, 0],
  [20115, 11101, 7082, 2020, 4875, 1611, 998, 0, 926, 423, 230, 0, 125, 0, 0, 0],
  [44099, 23984, 15155, 4054, 10330, 3248, 2020, 0, 1704, 778, 423, 0, 230, 0, 0, 0],
  [95272, 51173, 32064, 8080, 21652, 6497, 4054, 0, 3135, 1431, 778, 0, 423, 0, 0, 0],
  [203296, 108024, 67181, 16008, 44976, 12912, 8080, 0, 5767, 2632, 1431, 0, 778, 0, 0, 0],
  [429244, 225948, 139576, 31552, 92700, 25519, 16008, 0, 10608, 4841, 2632, 0, 1431, 0, 0, 0],
  [898076, 468832, 287860, 61912, 189768, 50192, 31552, 0, 19512, 8904, 4841, 0, 2632, 0, 0, 0],
  [1864048, 965972, 589840, 121008, 386165, 98305, 61912, 0, 35889, 16377, 8904, 0, 4841, 0, 0, 0],
  [3841914, 1977866, 1201662, 235690, 781664, 191824, 121008, 0, 66011, 30122, 16377, 0, 8904, 0, 0, 0]]

def tabFTT : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 3, 2, 2, 1, 2, 1, 1, 0],
  [7, 6, 5, 4, 5, 4, 3, 2, 9, 6, 4, 2, 4, 2, 1, 0],
  [32, 25, 20, 14, 16, 11, 8, 4, 23, 14, 10, 4, 7, 3, 2, 0],
  [116, 84, 64, 39, 52, 32, 22, 8, 54, 31, 21, 7, 16, 6, 4, 0],
  [370, 254, 186, 102, 146, 82, 54, 15, 122, 68, 44, 13, 32, 11, 7, 0],
  [1078, 708, 506, 252, 386, 200, 130, 28, 266, 144, 92, 24, 64, 20, 13, 0],
  [2944, 1866, 1304, 596, 980, 474, 304, 52, 566, 300, 188, 44, 129, 37, 24, 0],
  [7660, 4716, 3236, 1370, 2392, 1088, 692, 96, 1183, 617, 381, 81, 256, 68, 44, 0],
  [19187, 11527, 7791, 3075, 5679, 2443, 1547, 177, 2437, 1254, 766, 149, 506, 125, 81, 0],
  [46621, 27434, 18299, 6772, 13179, 5388, 3401, 326, 4963, 2526, 1528, 274, 996, 230, 149, 0],
  [110496, 63875, 42120, 14686, 30000, 11701, 7372, 600, 10013, 5050, 3030, 504, 1951, 423, 274, 0],
  [256504, 146008, 95312, 31437, 67208, 25088, 15790, 1104, 20044, 10031, 5977, 927, 3808, 778, 504, 0],
  [585076, 328572, 212564, 66556, 148516, 53204, 33468, 2031, 39860, 19816, 11736, 1705, 7408, 1431, 927, 0],
  [1314588, 729512, 468148, 139576, 324324, 111760, 70292, 3736, 78820, 38960, 22952, 3136, 14368, 2632, 1705, 0],
  [2915392, 1600804, 1019808, 290296, 700968, 232820, 146448, 6872, 155100, 76280, 44728, 5768, 27793, 4841, 3136, 0],
  [6392072, 3476680, 2200200, 599396, 1501280, 481472, 302936, 12640, 303901, 148801, 86889, 10609, 53632, 8904, 5768, 0]]

def tabTFF : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0],
  [2, 2, 2, 2, 3, 2, 1, 0, 3, 2, 1, 0, 1, 0, 0, 0],
  [12, 10, 8, 6, 6, 4, 2, 0, 7, 4, 2, 0, 1, 0, 0, 0],
  [43, 31, 24, 14, 18, 10, 6, 0, 14, 7, 4, 0, 2, 0, 0, 0],
  [130, 87, 62, 31, 48, 24, 14, 0, 27, 13, 7, 0, 4, 0, 0, 0],
  [354, 224, 155, 68, 114, 52, 31, 0, 51, 24, 13, 0, 7, 0, 0, 0],
  [898, 544, 368, 144, 267, 112, 68, 0, 95, 44, 24, 0, 13, 0, 0, 0],
  [2172, 1274, 844, 300, 604, 236, 144, 0, 176, 81, 44, 0, 24, 0, 0, 0],
  [5070, 2898, 1891, 617, 1332, 488, 300, 0, 325, 149, 81, 0, 44, 0, 0, 0],
  [11516, 6446, 4152, 1254, 2889, 998, 617, 0, 599, 274, 149, 0, 81, 0, 0, 0],
  [25602, 14086, 8972, 2526, 6172, 2020, 1254, 0, 1103, 504, 274, 0, 149, 0, 0, 0],
  [55935, 30333, 19136, 5050, 13026, 4054, 2526, 0, 2030, 927, 504, 0, 274, 0, 0, 0],
  [120460, 64525, 40364, 10031, 27216, 8080, 5050, 0, 3735, 1705, 927, 0, 504, 0, 0, 0],
  [256300, 135840, 84341, 19816, 56372, 16008, 10031, 0, 6871, 3136, 1705, 0, 927, 0, 0, 0],
  [539724, 283424, 174800, 38960, 115893, 31552, 19816, 0, 12639, 5768, 3136, 0, 1705, 0, 0, 0],
  [1126480, 586756, 359704, 76280, 236712, 61912, 38960, 0, 23248, 10609, 5768, 0, 3136, 0, 0, 0],
  [2332900, 1206420, 735557, 148801, 480712, 121008, 76280, 0, 42761, 19513, 10609, 0, 5768, 0, 0, 0],
  [4798350, 2465450, 1495742, 289322, 971247, 235690, 148801, 0, 78651, 35890, 19513, 0, 10609, 0, 0, 0]]

def tabTFT : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0],
  [2, 2, 2, 2, 2, 2, 2, 2, 5, 4, 3, 2, 3, 2, 1, 0],
  [13, 11, 10, 8, 9, 7, 6, 4, 15, 10, 8, 4, 6, 3, 2, 0],
  [58, 45, 36, 25, 32, 22, 16, 8, 39, 24, 17, 7, 14, 6, 4, 0],
  [210, 152, 116, 71, 94, 58, 40, 15, 94, 55, 37, 13, 28, 11, 7, 0],
  [666, 456, 336, 184, 264, 148, 99, 28, 214, 120, 79, 24, 57, 20, 13, 0],
  [1936, 1270, 908, 452, 698, 362, 236, 52, 470, 256, 164, 44, 116, 37, 24, 0],
  [5282, 3346, 2340, 1070, 1760, 852, 548, 96, 1006, 536, 337, 81, 232, 68, 44, 0],
  [13734, 8452, 5804, 2458, 4295, 1955, 1247, 177, 2111, 1105, 685, 149, 462, 125, 81, 0],
  [34396, 20662, 13970, 5518, 10194, 4390, 2784, 326, 4363, 2252, 1379, 274, 915, 230, 149, 0],
  [83585, 49189, 32822, 12160, 23651, 9681, 6118, 600, 8909, 4546, 2756, 504, 1802, 423, 274, 0],
  [198156, 114571, 75576, 26387, 53856, 21034, 13264, 1104, 18013, 9104, 5473, 927, 3534, 778, 504, 0],
  [460172, 262016, 171096, 56525, 120700, 45124, 28418, 2031, 36124, 18111, 10809, 1705, 6904, 1431, 927, 0],
  [1050108, 589936, 381776, 119760, 266848, 95752, 60261, 3736, 71948, 35824, 21247, 3136, 13441, 2632, 1705, 0],
  [2360616, 1310508, 841272, 251336, 583044, 201268, 126632, 6872, 142460, 70512, 41592, 5768, 26088, 4841, 3136, 0],
  [5237900, 2877284, 1833624, 523116, 1260832, 419560, 263976, 12640, 280652, 138192, 81121, 10609, 50496, 8904, 5768, 0],
  [11490292, 6252392, 3958152, 1080868, 2701837, 868213, 546365, 23249, 550461, 269809, 157705, 19513, 97498, 16377, 10609, 0]]

def tabTTF : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 0],
  [4, 4, 4, 4, 4, 4, 4, 4, 9, 7, 6, 4, 5, 3, 2, 0],
  [25, 21, 19, 15, 18, 14, 12, 8, 27, 18, 14, 7, 12, 6, 4, 0],
  [110, 85, 68, 47, 60, 41, 30, 15, 71, 44, 31, 13, 25, 11, 7, 0],
  [394, 284, 217, 132, 176, 108, 75, 28, 171, 100, 68, 24, 51, 20, 13, 0],
  [1242, 848, 624, 340, 492, 275, 184, 52, 390, 219, 144, 44, 105, 37, 24, 0],
  [3596, 2354, 1682, 834, 1292, 668, 436, 96, 858, 468, 300, 81, 212, 68, 44, 0],
  [9782, 6186, 4324, 1970, 3252, 1570, 1011, 177, 1838, 980, 617, 149, 425, 125, 81, 0],
  [25382, 15600, 10706, 4520, 7922, 3598, 2296, 326, 3860, 2022, 1254, 274, 847, 230, 149, 0],
  [63470, 38088, 25740, 10140, 18776, 8070, 5120, 600, 7983, 4123, 2526, 504, 1677, 423, 274, 0],
  [154057, 90587, 60421, 22333, 43526, 17786, 11244, 1104, 16309, 8326, 5050, 927, 3304, 778, 504, 0],
  [364900, 210843, 139032, 48445, 99048, 38627, 24364, 2031, 32989, 16680, 10031, 1705, 6481, 1431, 927, 0],
  [846812, 481912, 314595, 103752, 221872, 82840, 52181, 3736, 66181, 33192, 19816, 3136, 12663, 2632, 1705, 0],
  [1931372, 1084560, 701696, 219784, 490344, 175749, 110624, 6872, 131852, 65671, 38960, 5768, 24657, 4841, 3136, 0],
  [4339824, 2408452, 1545764, 461204, 1071064, 369368, 232424, 12640, 261140, 129288, 76280, 10609, 47864, 8904, 5768, 0],
  [9626244, 5286420, 3368312, 959860, 2315672, 769908, 484453, 23249, 514572, 253432, 148801, 19513, 92657, 16377, 10609, 0],
  [21111220, 11484976, 7269620, 1983200, 4961426, 1593114, 1002622, 42762, 1009462, 494890, 289322, 35890, 178923, 30122, 19513, 0]]

def tabTTT : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 4, 3, 3, 2, 3, 2, 2, 1],
  [8, 7, 6, 5, 6, 5, 4, 3, 13, 9, 7, 4, 7, 4, 3, 1],
  [40, 32, 26, 19, 22, 16, 12, 7, 36, 23, 17, 8, 14, 7, 5, 1],
  [156, 116, 90, 58, 74, 48, 34, 15, 90, 54, 38, 15, 30, 13, 9, 1],
  [526, 370, 276, 160, 220, 130, 88, 30, 212, 122, 82, 28, 62, 24, 16, 1],
  [1604, 1078, 782, 412, 606, 330, 218, 58, 478, 266, 174, 52, 126, 44, 29, 1],
  [4548, 2944, 2086, 1008, 1586, 804, 522, 110, 1044, 566, 362, 96, 255, 81, 53, 1],
  [12208, 7660, 5322, 2378, 3978, 1892, 1214, 206, 2227, 1183, 743, 177, 511, 149, 97, 1],
  [31395, 19187, 13113, 5453, 9657, 4335, 2761, 383, 4664, 2437, 1509, 326, 1017, 274, 178, 1],
  [78016, 46621, 31412, 12225, 22836, 9723, 6162, 709, 9627, 4963, 3037, 600, 2013, 504, 327, 1],
  [188512, 110496, 73532, 26911, 52836, 21424, 13534, 1309, 19640, 10013, 6067, 1104, 3964, 927, 601, 1],
  [445016, 256504, 168844, 58348, 120044, 46512, 29324, 2413, 39684, 20044, 12044, 2031, 7772, 1705, 1105, 1],
  [1030092, 585076, 381408, 124904, 268560, 99716, 62792, 4444, 79544, 39860, 23780, 3736, 15180, 3136, 2032, 1],
  [2344680, 1314588, 849556, 264480, 592884, 211476, 133084, 8180, 158364, 78820, 46732, 6872, 29548, 5768, 3737, 1],
  [5260072, 2915392, 1869364, 554776, 1293852, 444296, 279532, 15052, 313464, 155100, 91460, 12640, 57341, 10609, 6873, 1]]

def tabOf : Bool × Bool × Bool → List (List ℕ)
  | (false, false, false) => tabFFF
  | (false, false, true) => tabFFT
  | (false, true, false) => tabFTF
  | (false, true, true) => tabFTT
  | (true, false, false) => tabTFF
  | (true, false, true) => tabTFT
  | (true, true, false) => tabTTF
  | (true, true, true) => tabTTT

def L : Module.End ℕ (St → ℕ) where
  toFun := Lf
  map_add' x y := by
    funext u
    simp only [Lf, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases step u a <;> simp
  map_smul' c x := by
    funext u
    simp only [Lf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases step u a <;> simp

def e (t : St) : St → ℕ := fun u => if u = t then 1 else 0

def tgt (s : Bool × Bool × Bool) : St := (s.1, s.2.1, s.2.2, true)
def src (s : Bool × Bool × Bool) : St := (s.1, s.2.1, s.2.2, false)

lemma tab_base : ∀ s, e (tgt s) = toFun ((tabOf s).getD 0 []) := by decide

lemma tab_steps : ∀ s, ∀ j < 18, Lv ((tabOf s).getD j []) = (tabOf s).getD (j + 1) [] := by decide

lemma tab_spec (s : Bool × Bool × Bool) : ∀ j ≤ 18, (L ^ j) (e (tgt s)) = toFun ((tabOf s).getD j []) := by
  intro j
  induction j with
  | zero => intro _; simpa using tab_base s
  | succ j ih =>
    intro hj
    rw [pow_succ', Module.End.mul_apply, ih (by omega)]
    change Lf _ = _
    rw [Lf_toFun, tab_steps s j (by omega)]

def T (k : ℕ) : ℕ := ∑ s : Bool × Bool × Bool, (L ^ k) (e (tgt s)) (src s)

lemma vec_rel (s : Bool × Bool × Bool) :
    (L ^ 15) (e (tgt s)) + 17 • (L ^ 13) (e (tgt s)) + 5 • (L ^ 11) (e (tgt s)) + 29 • (L ^ 9) (e (tgt s)) + 3 • (L ^ 7) (e (tgt s)) + 3 • (L ^ 5) (e (tgt s)) + 3 • (L ^ 4) (e (tgt s)) + 7 • (L ^ 3) (e (tgt s)) =
    7 • (L ^ 14) (e (tgt s)) + 15 • (L ^ 12) (e (tgt s)) + 19 • (L ^ 10) (e (tgt s)) + 3 • (L ^ 8) (e (tgt s)) + 21 • (L ^ 6) (e (tgt s)) + (L ^ 2) (e (tgt s)) + (L ^ 1) (e (tgt s)) + (L ^ 0) (e (tgt s)) := by
  rw [tab_spec s 15 (by norm_num), tab_spec s 13 (by norm_num), tab_spec s 11 (by norm_num), tab_spec s 9 (by norm_num), tab_spec s 7 (by norm_num), tab_spec s 5 (by norm_num), tab_spec s 4 (by norm_num), tab_spec s 3 (by norm_num), tab_spec s 14 (by norm_num), tab_spec s 12 (by norm_num), tab_spec s 10 (by norm_num), tab_spec s 8 (by norm_num), tab_spec s 6 (by norm_num), tab_spec s 2 (by norm_num), tab_spec s 1 (by norm_num), tab_spec s 0 (by norm_num)]
  revert s
  decide

lemma T_rec (k : ℕ) :
    T (k + 15) + 17 * T (k + 13) + 5 * T (k + 11) + 29 * T (k + 9) + 3 * T (k + 7) + 3 * T (k + 5) + 3 * T (k + 4) + 7 * T (k + 3) =
    7 * T (k + 14) + 15 * T (k + 12) + 19 * T (k + 10) + 3 * T (k + 8) + 21 * T (k + 6) + T (k + 2) + T (k + 1) + T (k + 0) := by
  have key : ∀ s, (L ^ (k + 15)) (e (tgt s)) + 17 • (L ^ (k + 13)) (e (tgt s)) + 5 • (L ^ (k + 11)) (e (tgt s)) + 29 • (L ^ (k + 9)) (e (tgt s)) + 3 • (L ^ (k + 7)) (e (tgt s)) + 3 • (L ^ (k + 5)) (e (tgt s)) + 3 • (L ^ (k + 4)) (e (tgt s)) + 7 • (L ^ (k + 3)) (e (tgt s)) =
      7 • (L ^ (k + 14)) (e (tgt s)) + 15 • (L ^ (k + 12)) (e (tgt s)) + 19 • (L ^ (k + 10)) (e (tgt s)) + 3 • (L ^ (k + 8)) (e (tgt s)) + 21 • (L ^ (k + 6)) (e (tgt s)) + (L ^ (k + 2)) (e (tgt s)) + (L ^ (k + 1)) (e (tgt s)) + (L ^ (k + 0)) (e (tgt s)) := by
    intro s
    have h := congrArg (L ^ k) (vec_rel s)
    simp only [map_add, map_nsmul, ← Module.End.mul_apply, ← pow_add] at h
    exact h
  simp only [T, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := congrFun (key s) (src s)
  simpa using h

lemma T_val (j : ℕ) (hj : j ≤ 18) : T j = ∑ s : Bool × Bool × Bool, toFun ((tabOf s).getD j []) (src s) := by
  unfold T
  exact Finset.sum_congr rfl fun s _ => by rw [tab_spec s j hj]

lemma T_vals : T 4 = 96 ∧ T 5 = 265 ∧ T 6 = 672 ∧ T 7 = 1617 ∧ T 8 = 3776 ∧ T 9 = 8577 ∧ T 10 = 19080 ∧ T 11 = 41745 ∧ T 12 = 90048 ∧ T 13 = 191945 ∧ T 14 = 404992 ∧ T 15 = 846945 ∧ T 16 = 1757440 ∧ T 17 = 3621697 ∧ T 18 = 7417800 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [T_val _ (by norm_num)]; decide)

def foldS : Option St → List Ltr → Option St
  | o, [] => o
  | o, a :: l => foldS (o.bind fun s => step s a) l

lemma foldS_none (l : List Ltr) : foldS none l = none := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [foldS] using ih

lemma foldS_append (o : Option St) (l : List Ltr) (a : Ltr) :
    foldS o (l ++ [a]) = (foldS o l).bind fun s => step s a := by
  induction l generalizing o with
  | nil => rfl
  | cons b l ih => simp [foldS, ih]

def cnt (k : ℕ) (u t : St) : ℕ :=
  (Finset.univ.filter (fun v : Fin k → Ltr => foldS (some u) (List.ofFn v) = some t)).card

lemma cnt_succ (k : ℕ) (u t : St) :
    cnt (k + 1) u t = ∑ a : Ltr, (step u a).elim 0 (fun v => cnt k v t) := by
  unfold cnt
  rw [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => Ltr).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, foldS,
    Option.bind_some]
  cases h : step u a with
  | none => simp [foldS_none]
  | some v => simp only [Option.elim_some, Finset.card_filter]

lemma cnt_zero (u t : St) : cnt 0 u t = e t u := by
  unfold cnt e
  by_cases h : u = t
  · subst h; simp [foldS]
  · simp [foldS, h]


open Classical
section inv

variable (s : Bool × Bool × Bool) (w : ℕ → Ltr)

def pre (c : ℕ) : Prop := (c = 0 ∧ s.1 = true) ∨ (c = 1 ∧ s.2.1 = true) ∨ (c = 2 ∧ s.2.2 = true)

def hit (m c : ℕ) : Prop := ∃ i < m, ∃ d : Fin 4, w i = some d ∧ i + d.val = c

def occ (m c : ℕ) : Prop := pre s c ∨ hit w m c

def ok (m : ℕ) : Prop :=
  (∀ i < m, ∀ j < m, ∀ d e : Fin 4, w i = some d → w j = some e → i + d.val = j + e.val → i = j) ∧
  (∀ i < m, ∀ d : Fin 4, w i = some d → ¬ pre s (i + d.val)) ∧
  (∀ i < m, ∀ j < m, w i = none → w j = none → i = j)

noncomputable def spec (m : ℕ) : Option St :=
  if ok s w m then
    some (decide (occ s w m m), decide (occ s w m (m + 1)), decide (occ s w m (m + 2)),
      decide (∃ i < m, w i = none))
  else none

end inv


variable {s : Bool × Bool × Bool} {w : ℕ → Ltr}

lemma pre_ge {c : ℕ} (h : 3 ≤ c) : ¬ pre s c := by
  unfold pre; omega

lemma occ_far (m : ℕ) : ¬ occ s w m (m + 3) := by
  rintro (h | ⟨i, hi, d, -, hd⟩)
  · exact pre_ge (by omega) h
  · have := d.isLt; omega

lemma hit_none {m c : ℕ} (hw : w m = none) : hit w (m + 1) c ↔ hit w m c := by
  constructor
  · rintro ⟨i, hi, d, hd, hc⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ⟨i, hi, d, hd, hc⟩
    · simp [hw] at hd
  · rintro ⟨i, hi, d, hd, hc⟩; exact ⟨i, by omega, d, hd, hc⟩

lemma hit_some {m c : ℕ} {d : Fin 4} (hw : w m = some d) :
    hit w (m + 1) c ↔ hit w m c ∨ c = m + d.val := by
  constructor
  · rintro ⟨i, hi, d', hd, hc⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Or.inl ⟨i, hi, d', hd, hc⟩
    · rw [hw] at hd; cases hd; exact Or.inr hc.symm
  · rintro (⟨i, hi, d', hd, hc⟩ | hc)
    · exact ⟨i, by omega, d', hd, hc⟩
    · exact ⟨m, by omega, d, hw, hc.symm⟩

lemma ok_mono {m : ℕ} (h : ok s w (m + 1)) : ok s w m :=
  ⟨fun i hi j hj => h.1 i (by omega) j (by omega), fun i hi => h.2.1 i (by omega),
    fun i hi j hj => h.2.2 i (by omega) j (by omega)⟩

lemma ok_none {m : ℕ} (h : ok s w m) (hw : w m = none) :
    ok s w (m + 1) ↔ ¬ ∃ i < m, w i = none := by
  constructor
  · rintro h' ⟨i, hi, hn⟩
    have := h'.2.2 i (by omega) m (by omega) hn hw; omega
  · intro hr
    refine ⟨fun i hi j hj d e hd he hij => ?_, fun i hi d hd => ?_, fun i hi j hj hn hn' => ?_⟩
    · have : i ≠ m := by rintro rfl; simp [hw] at hd
      have : j ≠ m := by rintro rfl; simp [hw] at he
      exact h.1 i (by omega) j (by omega) d e hd he hij
    · have : i ≠ m := by rintro rfl; simp [hw] at hd
      exact h.2.1 i (by omega) d hd
    · by_contra hne
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hr ⟨i, hi, hn⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hr ⟨j, hj, hn'⟩
        · exact hne rfl

lemma ok_some {m : ℕ} {d : Fin 4} (h : ok s w m) (hw : w m = some d) :
    ok s w (m + 1) ↔ ¬ occ s w m (m + d.val) := by
  constructor
  · rintro h' (hp | ⟨i, hi, e, he, hc⟩)
    · exact h'.2.1 m (by omega) d hw hp
    · have := h'.1 i (by omega) m (by omega) e d he hw hc; omega
  · intro hn
    refine ⟨fun i hi j hj d1 e1 hd he hij => ?_, fun i hi d1 hd => ?_, fun i hi j hj hn1 hn' => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h.1 i hi j hj d1 e1 hd he hij
        · rw [hw] at he; cases he
          exact absurd (Or.inr ⟨i, hi, d1, hd, hij⟩) hn
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [hw] at hd; cases hd
          exact absurd (Or.inr ⟨j, hj, e1, he, hij.symm⟩) hn
        · rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h.2.1 i hi d1 hd
      · rw [hw] at hd; cases hd; exact fun hp => hn (Or.inl hp)
    · have : i ≠ m := by rintro rfl; simp [hw] at hn1
      have : j ≠ m := by rintro rfl; simp [hw] at hn'
      exact h.2.2 i (by omega) j (by omega) hn1 hn'

lemma rs_none {m : ℕ} (hw : w m = none) : (∃ i < m + 1, w i = none) := ⟨m, by omega, hw⟩

lemma rs_some {m : ℕ} {d : Fin 4} (hw : w m = some d) :
    (∃ i < m + 1, w i = none) ↔ ∃ i < m, w i = none := by
  constructor
  · rintro ⟨i, hi, hn⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ⟨i, hi, hn⟩
    · simp [hw] at hn
  · rintro ⟨i, hi, hn⟩; exact ⟨i, by omega, hn⟩

lemma occ_none {m c : ℕ} (hw : w m = none) : occ s w (m + 1) c ↔ occ s w m c := by
  unfold occ; rw [hit_none hw]

lemma occ_some {m c : ℕ} {d : Fin 4} (hw : w m = some d) :
    occ s w (m + 1) c ↔ occ s w m c ∨ c = m + d.val := by
  unfold occ; rw [hit_some hw]; tauto

lemma spec_succ (m : ℕ) :
    (spec s w m).bind (fun u => step u (w m)) = spec s w (m + 1) := by
  by_cases h : ok s w m
  swap
  · rw [spec, if_neg h, spec, if_neg (fun h' => h (ok_mono h'))]; rfl
  have far := occ_far (s := s) (w := w) m
  unfold spec
  rw [if_pos h, Option.bind_some]
  cases hw : w m with
  | none =>
    simp only [step, ok_none h hw, decide_eq_true_eq]
    split_ifs with h1
    · rfl
    · simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_decide, occ_none hw]
      have h3 : m + 1 + 2 = m + 3 := by omega
      have h4 : m + 1 + 1 = m + 2 := by omega
      simp only [h3, h4, far, rs_none hw]
      simp
  | some d =>
    simp only [ok_some h hw, rs_some hw, occ_some hw]
    fin_cases d <;>
      simp only [step, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        if_true, if_false, decide_eq_true_eq, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      split_ifs <;>
      simp_all only [Option.some.injEq, Prod.mk.injEq, decide_eq_decide, add_zero, not_true,
        not_false_eq_true] <;>
      simp_all [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]


lemma inv (m : ℕ) : foldS (some (src s)) ((List.range m).map w) = spec s w m := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.map_nil, foldS, spec]
    have h0 : ok s w 0 := ⟨by omega, by omega, by omega⟩
    rw [if_pos h0]
    simp only [src, occ, hit, Option.some.injEq, Prod.mk.injEq, pre]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, foldS_append, ih, spec_succ]

lemma mod_cases {N x y : ℕ} (hN : 0 < N) (hx : x < 2 * N) (hy : y < 2 * N) (h : x % N = y % N) :
    x = y ∨ x = y + N ∨ y = x + N := by
  have h1 := Nat.div_add_mod x N
  have h2 := Nat.div_add_mod y N
  have q1 : x / N < 2 := (Nat.div_lt_iff_lt_mul hN).2 (by linarith)
  have q2 : y / N < 2 := (Nat.div_lt_iff_lt_mul hN).2 (by linarith)
  interval_cases hq1 : x / N <;> interval_cases hq2 : y / N <;> omega

def GoodN (N : ℕ) (w : ℕ → Ltr) : Prop :=
  (∀ i < N, ∀ j < N, ∀ d e : Fin 4, w i = some d → w j = some e →
    (i + d.val) % N = (j + e.val) % N → i = j) ∧
  (∃ i < N, w i = none) ∧ (∀ i < N, ∀ j < N, w i = none → w j = none → i = j)

def Wr (N : ℕ) (w : ℕ → Ltr) (s : Bool × Bool × Bool) : Prop :=
  (s.1 = true ↔ hit w N N) ∧ (s.2.1 = true ↔ hit w N (N + 1)) ∧ (s.2.2 = true ↔ hit w N (N + 2))

lemma final (N : ℕ) (hN : 3 ≤ N) :
    foldS (some (src s)) ((List.range N).map w) = some (tgt s) ↔ GoodN N w ∧ Wr N w s := by
  rw [inv]
  unfold spec
  have p0 : ¬ pre s N := pre_ge hN
  have p1 : ¬ pre s (N + 1) := pre_ge (by omega)
  have p2 : ¬ pre s (N + 2) := pre_ge (by omega)
  -- pre s c, for c < 3, in terms of s
  have hpre : ∀ c, pre s c ↔ c < 3 ∧ ((c = 0 ∧ s.1 = true) ∨ (c = 1 ∧ s.2.1 = true) ∨ (c = 2 ∧ s.2.2 = true)) := by
    intro c; unfold pre
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [h]
    · rintro ⟨-, h⟩; exact h
  split_ifs with hok
  · simp only [tgt, Option.some.injEq, Prod.mk.injEq, occ, p0, p1, p2, false_or, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨fun i hi j hj d e hd he hm => ?_, h4, hok.2.2⟩, ?_, ?_, ?_⟩
      · have hd4 := d.isLt
        have he4 := e.isLt
        rcases mod_cases (by omega) (by omega : i + d.val < 2 * N) (by omega : j + e.val < 2 * N) hm
          with hc | hc | hc
        · exact hok.1 i hi j hj d e hd he hc
        · -- column j + e < 3 hit linearly, and wraps with i
          exfalso
          apply hok.2.1 j hj e he
          rw [hpre]
          refine ⟨by omega, ?_⟩
          have hh : hit w N (N + (j + e.val)) := ⟨i, hi, d, hd, by omega⟩
          have : j + e.val = 0 ∨ j + e.val = 1 ∨ j + e.val = 2 := by omega
          rcases this with h0 | h0 | h0 <;> rw [h0] at hh <;> simp_all
        · exfalso
          apply hok.2.1 i hi d hd
          rw [hpre]
          refine ⟨by omega, ?_⟩
          have hh : hit w N (N + (i + d.val)) := ⟨j, hj, e, he, by omega⟩
          have : i + d.val = 0 ∨ i + d.val = 1 ∨ i + d.val = 2 := by omega
          rcases this with h0 | h0 | h0 <;> rw [h0] at hh <;> simp_all
      · rw [← h1]; simp
      · rw [← h2]; simp
      · rw [← h3]; simp
    · rintro ⟨hg, w1, w2, w3⟩
      refine ⟨?_, ?_, ?_, hg.2.1⟩
      · cases hs : s.1 <;> simp_all
      · cases hs : s.2.1 <;> simp_all
      · cases hs : s.2.2 <;> simp_all
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨hg, w1, w2, w3⟩
    apply hok
    refine ⟨fun i hi j hj d e hd he hc => hg.1 i hi j hj d e hd he (by rw [hc]), ?_, hg.2.2⟩
    intro i hi d hd hp
    rw [hpre] at hp
    obtain ⟨hlt, hp⟩ := hp
    have hw : hit w N (N + (i + d.val)) := by
      rcases hp with ⟨h0, hs⟩ | ⟨h0, hs⟩ | ⟨h0, hs⟩
      · rw [h0]; simpa using w1.1 hs
      · rw [h0]; exact w2.1 hs
      · rw [h0]; exact w3.1 hs
    obtain ⟨j, hj, e, he, hje⟩ := hw
    have := hg.1 i hi j hj d e hd he (by
      rw [hje, Nat.add_mod_left])
    subst this
    rw [hd] at he; cases he; omega


variable {n : ℕ}

lemma modoff {N i d : ℕ} (hi : i < N) (hd : d < N) : ((i + d) % N + N - i) % N = d := by
  rcases lt_or_ge (i + d) N with h | h
  · rw [Nat.mod_eq_of_lt h, show i + d + N - i = d + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hd]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : i + d - N < N),
      show i + d - N + N - i = d by omega, Nat.mod_eq_of_lt hd]

lemma modback' {N i j : ℕ} (hi : i < N) (hj : j < N) : (i + (j + N - i) % N) % N = j := by
  rw [Nat.add_mod_mod, show i + (j + N - i) = j + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj]

def cyc (i : Fin (n + 1)) (d : Fin 4) : Fin (n + 1) :=
  ⟨(i.val + d.val) % (n + 1), Nat.mod_lt _ n.succ_pos⟩

lemma cyc_inj (hn : 3 ≤ n) {i : Fin (n + 1)} {d e : Fin 4} (h : cyc i d = cyc i e) : d = e := by
  have h' : (i.val + d.val) % (n + 1) = (i.val + e.val) % (n + 1) := congrArg Fin.val h
  have h1 := modoff (N := n + 1) i.isLt (by have := d.isLt; omega : d.val < n + 1)
  have h2 := modoff (N := n + 1) i.isLt (by have := e.isLt; omega : e.val < n + 1)
  rw [h'] at h1
  exact Fin.ext (h1.symm.trans h2)

lemma cyc_board (hn : 3 ≤ n) (i : Fin (n + 1)) (d : Fin 4) : (i, cyc i d) ∈ board (n + 1) := by
  simp only [board, Finset.mem_filter, Finset.mem_univ, true_and, cyc]
  rw [modoff i.isLt (by have := d.isLt; omega)]
  exact d.isLt

noncomputable def phi (v : Fin (n + 1) → Ltr) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  (Finset.univ.filter (fun i => v i ≠ none)).image (fun i => (i, cyc i ((v i).getD 0)))

lemma mem_phi {v : Fin (n + 1) → Ltr} {p : Fin (n + 1) × Fin (n + 1)} :
    p ∈ phi v ↔ ∃ d, v p.1 = some d ∧ p.2 = cyc p.1 d := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hi
    exact ⟨d, hd, by simp [hd]⟩
  · rintro ⟨d, hd, hp⟩
    refine Finset.mem_image.2 ⟨p.1, by simp [hd], ?_⟩
    ext <;> simp [hd, hp]

lemma card_phi (v : Fin (n + 1) → Ltr) :
    (phi v).card + (Finset.univ.filter (fun i => v i = none)).card = n + 1 := by
  rw [phi, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), add_comm,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

def GoodF (v : Fin (n + 1) → Ltr) : Prop :=
  (∀ i j : Fin (n + 1), ∀ d e : Fin 4, v i = some d → v j = some e → cyc i d = cyc j e → i = j) ∧
  (Finset.univ.filter (fun i => v i = none)).card = 1

lemma phi_inj (hn : 3 ≤ n) {v v' : Fin (n + 1) → Ltr} (h : phi v = phi v') : v = v' := by
  have key : ∀ v v' : Fin (n + 1) → Ltr, phi v = phi v' → ∀ i d, v i = some d → v' i = some d := by
    intro v v' h i d hd
    have hm : (i, cyc i d) ∈ phi v' := h ▸ mem_phi.2 ⟨d, hd, rfl⟩
    obtain ⟨e, he, hce⟩ := mem_phi.1 hm
    rw [cyc_inj hn hce]; exact he
  funext i
  cases hv : v i with
  | some d => exact (key v v' h i d hv).symm
  | none =>
    cases hv' : v' i with
    | none => rfl
    | some e => have := key v' v h.symm i e hv'; rw [hv] at this; cases this

lemma phi_mem (hn : 3 ≤ n) {v : Fin (n + 1) → Ltr} (hg : GoodF v) :
    phi v ∈ ((board (n + 1)).powersetCard n).filter IsRookPlacement := by
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨fun p hp => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨d, -, hp⟩ := mem_phi.1 hp
    have := cyc_board hn p.1 d
    rwa [← hp] at this
  · have := card_phi v; rw [hg.2] at this; omega
  · intro p hp q hq h
    obtain ⟨d, hd, hp'⟩ := mem_phi.1 hp
    obtain ⟨e, he, hq'⟩ := mem_phi.1 hq
    rw [h] at hd hp'; rw [hd] at he; cases he
    exact Prod.ext h (hp'.trans hq'.symm)
  · intro p hp q hq h
    obtain ⟨d, hd, hp'⟩ := mem_phi.1 hp
    obtain ⟨e, he, hq'⟩ := mem_phi.1 hq
    have h1 : p.1 = q.1 := hg.1 p.1 q.1 d e hd he (hp'.symm.trans (h.trans hq'))
    exact Prod.ext h1 h

lemma phi_surj (hn : 3 ≤ n) (S : Finset (Fin (n + 1) × Fin (n + 1)))
    (hS : S ∈ ((board (n + 1)).powersetCard n).filter IsRookPlacement) :
    ∃ v, GoodF v ∧ phi v = S := by
  classical
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  obtain ⟨⟨hsub, hcard⟩, hrow, hcol⟩ := hS
  let v : Fin (n + 1) → Ltr := fun i =>
    if h : ∃ d, (i, cyc i d) ∈ S then some (Classical.choose h) else none
  have hv1 : ∀ i d, v i = some d → (i, cyc i d) ∈ S := by
    intro i d hd
    simp only [v] at hd
    split_ifs at hd with h
    cases hd
    exact Classical.choose_spec h
  have hv2 : ∀ i, v i = none → ∀ d, (i, cyc i d) ∉ S := by
    intro i hi d hd
    simp only [v] at hi
    split_ifs at hi with h
    exact h ⟨d, hd⟩
  have hphi : phi v = S := by
    ext p
    rw [mem_phi]
    constructor
    · rintro ⟨d, hd, hp⟩
      have := hv1 _ _ hd
      rwa [← hp] at this
    · intro hp
      have hb := hsub hp
      simp only [board, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hpc : p = (p.1, cyc p.1 ⟨_, hb⟩) := by
        refine Prod.ext rfl (Fin.ext ?_)
        simp only [cyc]
        rw [modback' p.1.isLt p.2.isLt]
      cases hvp : v p.1 with
      | none => exact absurd (hpc ▸ hp) (hv2 _ hvp _)
      | some d =>
        refine ⟨d, rfl, ?_⟩
        have hm := hv1 _ _ hvp
        have := hrow _ hm _ hp rfl
        rw [← this]
  refine ⟨v, ⟨fun i j d e hd he hc => ?_, ?_⟩, hphi⟩
  · have := hcol _ (hv1 i d hd) _ (hv1 j e he) hc
    exact congrArg Prod.fst this
  · have := card_phi v; rw [hphi, hcard] at this; omega

lemma count_bij (hn : 3 ≤ n) :
    a (n + 1) = (Finset.univ.filter (fun v : Fin (n + 1) → Ltr => GoodF v)).card := by
  classical
  rw [a]
  symm
  apply Finset.card_bij (fun v _ => phi v)
  · intro v hv; exact phi_mem hn (Finset.mem_filter.1 hv).2
  · intro v _ v' _ h; exact phi_inj hn h
  · intro S hS
    obtain ⟨v, hv, h⟩ := phi_surj hn S hS
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, h⟩



def ext {N : ℕ} (v : Fin N → Ltr) : ℕ → Ltr := fun i => if h : i < N then v ⟨i, h⟩ else none

lemma ofFn_ext {N : ℕ} (v : Fin N → Ltr) : (List.range N).map (ext v) = List.ofFn v := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ext]
  rw [dif_pos (by simpa using h1)]

lemma GoodF_iff (v : Fin (n + 1) → Ltr) : GoodF v ↔ GoodN (n + 1) (ext v) := by
  have hext : ∀ i (h : i < n + 1), ext v i = v ⟨i, h⟩ := fun i h => dif_pos h
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a0, ha0⟩ := Finset.card_eq_one.1 h2
    have hmem : ∀ x, v x = none ↔ x = a0 := fun x => by
      have := congrArg (x ∈ ·) ha0; simpa using this
    refine ⟨fun i hi j hj d e hd he hm => ?_,
      ⟨a0, a0.isLt, by rw [hext _ a0.isLt]; exact (hmem a0).2 rfl⟩, fun i hi j hj hn hn' => ?_⟩
    · rw [hext i hi] at hd; rw [hext j hj] at he
      have := h1 ⟨i, hi⟩ ⟨j, hj⟩ d e hd he (Fin.ext hm)
      exact congrArg Fin.val this
    · rw [hext i hi] at hn; rw [hext j hj] at hn'
      have := ((hmem _).1 hn).trans ((hmem _).1 hn').symm
      exact congrArg Fin.val this
  · rintro ⟨h1, ⟨i0, hi0, hn0⟩, h3⟩
    refine ⟨fun i j d e hd he hc => Fin.ext (h1 i i.isLt j j.isLt d e
      (by rw [hext _ i.isLt]; exact hd) (by rw [hext _ j.isLt]; exact he) (congrArg Fin.val hc)), ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨⟨i0, hi0⟩, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx; exact Fin.ext (h3 x x.isLt i0 hi0 (by rw [hext _ x.isLt]; exact hx) hn0)
    · rintro rfl; rw [hext _ hi0] at hn0; exact hn0

lemma dec_eq_iff (A : Prop) [Decidable A] (x : Bool) : decide A = x ↔ (x = true ↔ A) := by
  cases x <;> simp

lemma cnt_eq (k : ℕ) (t : St) : ∀ u, cnt k u t = (L ^ k) (e t) u := by
  induction k with
  | zero => intro u; rw [cnt_zero, pow_zero, Module.End.one_apply]
  | succ k ih =>
    intro u
    rw [cnt_succ, pow_succ', Module.End.mul_apply]
    show _ = Lf _ u
    unfold Lf
    refine Finset.sum_congr rfl fun a _ => ?_
    cases step u a <;> simp [ih]

lemma count_fiber (hn : 2 ≤ n) :
    (Finset.univ.filter (fun v : Fin (n + 1) → Ltr => GoodF v)).card = T (n + 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : Fin (n + 1) → Ltr =>
    (decide (hit (ext v) (n + 1) (n + 1)), decide (hit (ext v) (n + 1) (n + 1 + 1)),
      decide (hit (ext v) (n + 1) (n + 1 + 2)))) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  unfold T
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← cnt_eq]
  unfold cnt
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← ofFn_ext, final (n + 1) (by omega), GoodF_iff]
  apply and_congr_right
  intro _
  obtain ⟨x, y, z⟩ := s
  simp only [Prod.mk.injEq, dec_eq_iff, Wr]

lemma a_eq_T (k : ℕ) (hk : 4 ≤ k) : a k = T k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [count_bij (by omega), count_fiber (by omega)]

lemma a_small : a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 18 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide


open PowerSeries

def cc : ℕ → ℤ
  | 0 => 1
  | 1 => -7
  | 2 => 17
  | 3 => -15
  | 4 => 5
  | 5 => -19
  | 6 => 29
  | 7 => -3
  | 8 => 3
  | 9 => -21
  | 10 => 3
  | 11 => 3
  | 12 => 7
  | 13 => -1
  | 14 => -1
  | 15 => -1
  | _ => 0

def rr : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -3
  | 3 => 7
  | 4 => 23
  | 5 => -156
  | 6 => 180
  | 7 => 21
  | 8 => 157
  | 9 => -432
  | 10 => 24
  | 11 => 41
  | 12 => 313
  | 13 => -56
  | 14 => -72
  | 15 => -101
  | 16 => 19
  | 17 => 19
  | 18 => 15
  | _ => 0

lemma DE_eq : ((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3 : PowerSeries ℤ) * ((1 - X) * (1 - X - X ^ 2 - X ^ 3)) =
    ∑ j ∈ Finset.range 16, C (cc j) * X ^ j := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc, map_one, map_neg, map_ofNat]
  ring

lemma R_eq : ((X + 4 * X ^ 2 - 15 * X ^ 3 : PowerSeries ℤ) *
      (((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3) * ((1 - X) * (1 - X - X ^ 2 - X ^ 3))) +
    X ^ 3 * (33 - 69 * X + 16 * X ^ 2 - 14 * X ^ 3 + 82 * X ^ 4 - 8 * X ^ 5 -
        20 * X ^ 6 - 38 * X ^ 7 + 9 * X ^ 8 + 9 * X ^ 9 + 8 * X ^ 10) *
      ((1 - X) * (1 - X - X ^ 2 - X ^ 3))) =
    ∑ k ∈ Finset.range 19, C (rr k) * X ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rr, map_one, map_neg, map_ofNat, map_zero]
  ring

set_option maxHeartbeats 2000000 in
lemma ps_main (f : ℕ → ℤ) (hv : f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 4 ∧ f 3 = 18 ∧ f 4 = 96 ∧ f 5 = 265 ∧ f 6 = 672 ∧ f 7 = 1617 ∧ f 8 = 3776 ∧ f 9 = 8577 ∧ f 10 = 19080 ∧ f 11 = 41745 ∧ f 12 = 90048 ∧ f 13 = 191945 ∧ f 14 = 404992 ∧ f 15 = 846945 ∧ f 16 = 1757440 ∧ f 17 = 3621697 ∧ f 18 = 7417800)
    (hrec : ∀ m : ℕ, f (m + 19) + -7 * f (m + 18) + 17 * f (m + 17) + -15 * f (m + 16) + 5 * f (m + 15) + -19 * f (m + 14) + 29 * f (m + 13) + -3 * f (m + 12) + 3 * f (m + 11) + -21 * f (m + 10) + 3 * f (m + 9) + 3 * f (m + 8) + 7 * f (m + 7) + -1 * f (m + 6) + -1 * f (m + 5) + -1 * f (m + 4) = 0) :
    (PowerSeries.mk f - (X + 4 * X ^ 2 - 15 * X ^ 3)) *
      ((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3) =
      X ^ 3 * (33 - 69 * X + 16 * X ^ 2 - 14 * X ^ 3 + 82 * X ^ 4 - 8 * X ^ 5 -
        20 * X ^ 6 - 38 * X ^ 7 + 9 * X ^ 8 + 9 * X ^ 9 + 8 * X ^ 10) := by
  have key : PowerSeries.mk f * (((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3) *
      ((1 - X) * (1 - X - X ^ 2 - X ^ 3))) = ∑ k ∈ Finset.range 19, C (rr k) * X ^ k := by
    rw [DE_eq]
    ext n
    rw [Finset.mul_sum, map_sum, map_sum]
    simp only [coeff_C_mul_X_pow]
    have hc1 : ∀ j, coeff n (PowerSeries.mk f * (C (cc j) * X ^ j)) =
        cc j * (if j ≤ n then f (n - j) else 0) := by
      intro j
      rw [show PowerSeries.mk f * (C (cc j) * X ^ j) = C (cc j) * (X ^ j * PowerSeries.mk f) by ring,
        coeff_C_mul, coeff_X_pow_mul', coeff_mk]
    simp only [hc1, Finset.sum_ite_eq, Finset.mem_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc, zero_add]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hv
    rcases lt_or_ge n 19 with hn | hn
    · interval_cases n <;> norm_num [rr, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 19 := ⟨n - 19, by omega⟩
      simp only [show ¬ (m + 19 < 19) by omega, if_false, show 0 ≤ m + 19 from by omega, show 1 ≤ m + 19 from by omega, show 2 ≤ m + 19 from by omega, show 3 ≤ m + 19 from by omega, show 4 ≤ m + 19 from by omega, show 5 ≤ m + 19 from by omega, show 6 ≤ m + 19 from by omega, show 7 ≤ m + 19 from by omega, show 8 ≤ m + 19 from by omega, show 9 ≤ m + 19 from by omega, show 10 ≤ m + 19 from by omega, show 11 ≤ m + 19 from by omega, show 12 ≤ m + 19 from by omega, show 13 ≤ m + 19 from by omega, show 14 ≤ m + 19 from by omega, show 15 ≤ m + 19 from by omega, if_true, show m + 19 - 1 = m + 18 from by omega, show m + 19 - 2 = m + 17 from by omega, show m + 19 - 3 = m + 16 from by omega, show m + 19 - 4 = m + 15 from by omega, show m + 19 - 5 = m + 14 from by omega, show m + 19 - 6 = m + 13 from by omega, show m + 19 - 7 = m + 12 from by omega, show m + 19 - 8 = m + 11 from by omega, show m + 19 - 9 = m + 10 from by omega, show m + 19 - 10 = m + 9 from by omega, show m + 19 - 11 = m + 8 from by omega, show m + 19 - 12 = m + 7 from by omega, show m + 19 - 13 = m + 6 from by omega, show m + 19 - 14 = m + 5 from by omega, show m + 19 - 15 = m + 4 from by omega, Nat.sub_zero]
      linarith [hrec m]
  have hE : ((1 - X) * (1 - X - X ^ 2 - X ^ 3) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff) h
    simp at this
  apply mul_right_cancel₀ hE
  linear_combination key - R_eq

end A5777

theorem OMA.solution : type_of% @OMA.S_oeis_a005777.main := by
  apply A5777.ps_main
  · obtain ⟨h1, h2, h3⟩ := A5777.a_small
    obtain ⟨t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18⟩ := A5777.T_vals
    exact ⟨by simp [OMA.S_oeis_a005777.a], by norm_num [h1], by norm_num [h2], by norm_num [h3], by norm_num [A5777.a_eq_T 4 (by norm_num), t4], by norm_num [A5777.a_eq_T 5 (by norm_num), t5], by norm_num [A5777.a_eq_T 6 (by norm_num), t6], by norm_num [A5777.a_eq_T 7 (by norm_num), t7], by norm_num [A5777.a_eq_T 8 (by norm_num), t8], by norm_num [A5777.a_eq_T 9 (by norm_num), t9], by norm_num [A5777.a_eq_T 10 (by norm_num), t10], by norm_num [A5777.a_eq_T 11 (by norm_num), t11], by norm_num [A5777.a_eq_T 12 (by norm_num), t12], by norm_num [A5777.a_eq_T 13 (by norm_num), t13], by norm_num [A5777.a_eq_T 14 (by norm_num), t14], by norm_num [A5777.a_eq_T 15 (by norm_num), t15], by norm_num [A5777.a_eq_T 16 (by norm_num), t16], by norm_num [A5777.a_eq_T 17 (by norm_num), t17], by norm_num [A5777.a_eq_T 18 (by norm_num), t18]⟩
  · intro m
    rw [A5777.a_eq_T (m + 4) (by omega), A5777.a_eq_T (m + 5) (by omega), A5777.a_eq_T (m + 6) (by omega), A5777.a_eq_T (m + 7) (by omega), A5777.a_eq_T (m + 8) (by omega), A5777.a_eq_T (m + 9) (by omega), A5777.a_eq_T (m + 10) (by omega), A5777.a_eq_T (m + 11) (by omega), A5777.a_eq_T (m + 12) (by omega), A5777.a_eq_T (m + 13) (by omega), A5777.a_eq_T (m + 14) (by omega), A5777.a_eq_T (m + 15) (by omega), A5777.a_eq_T (m + 16) (by omega), A5777.a_eq_T (m + 17) (by omega), A5777.a_eq_T (m + 18) (by omega), A5777.a_eq_T (m + 19) (by omega)]
    have h := A5777.T_rec (m + 4)
    simp only [add_assoc, Nat.reduceAdd] at h
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    linarith
