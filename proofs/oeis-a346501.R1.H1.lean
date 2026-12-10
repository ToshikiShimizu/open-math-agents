import OMAReductions.R_oeis_a346501_R1

-- Step oeis-a346501.R1.H1: hypothesis H1 of reduction oeis-a346501.R1
-- Credit: @ToshikiShimizu
-- 方針: 最初の 300 個の素数の表 PL を検証して Nat.nth Nat.Prime i = PL[i] を得る。各 n に、和が prime(n) になる
-- 2 個以上の素数のリスト fs を表 W で与える。k = fs.prod は合成数で、素因数分解の一意性
-- (Nat.primeFactorsList_unique) から sopfr k = fs.sum。k + prime(n) が素数であることをカーネル計算で確認する。

namespace OMA.A346501H1

open OMA.S_oeis_a346501

/-- 試し割り: d, d+1, ... で d * d ≤ m の範囲に m の約数がなければ true。fuel は再帰の燃料。 -/
def noDiv (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if m < d * d then true else if m % d = 0 then false else noDiv m fuel (d + 1)

/-- 計算可能な素数判定 (試し割り)。 -/
def isP (m : ℕ) : Bool := decide (2 ≤ m) && noDiv m m 2

theorem noDiv_sound {m : ℕ} (fuel : ℕ) : ∀ d, noDiv m fuel d = true →
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ m → ¬ k ∣ m := by
  induction fuel with
  | zero => intro d _ k h1 h2; omega
  | succ f ih =>
    intro d h k hdk hk hkk hdiv
    simp only [noDiv] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h k (by omega) (by omega) hkk hdiv

theorem noDiv_complete {m : ℕ} (hm : m.Prime) (fuel : ℕ) : ∀ d, 2 ≤ d → noDiv m fuel d = true := by
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [noDiv]
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h | h
      · omega
      · have : m * 2 ≤ m * d := Nat.mul_le_mul_left m hd
        rw [h] at h1 this
        omega
    · exact ih (d + 1) (by omega)

theorem isP_iff (m : ℕ) : isP m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, h⟩ := h
    by_contra hp
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega : 0 < m) hp
      simpa [sq] using this
    have hm' : m.minFac ≤ m := Nat.minFac_le (by omega)
    exact noDiv_sound m 2 h m.minFac hmf.two_le (by omega) hle (Nat.minFac_dvd m)
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.two_le, noDiv_complete h m 2 le_rfl⟩

/-- 区間 (lo, lo + l] の素数の個数 (計算可能版)。 -/
def cnt (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cnt lo l + (if isP (lo + l + 1) then 1 else 0)

theorem pi_succ (m : ℕ) :
    Nat.primeCounting (m + 1) = Nat.primeCounting m + (if (m + 1).Prime then 1 else 0) := by
  simp only [Nat.primeCounting, Nat.primeCounting']
  rw [Nat.count_succ]

theorem pi_add (lo l : ℕ) : Nat.primeCounting (lo + l) = Nat.primeCounting lo + cnt lo l := by
  induction l with
  | zero => simp [cnt]
  | succ l ih =>
    rw [show lo + (l + 1) = (lo + l) + 1 by omega, pi_succ, ih, cnt]
    by_cases h : (lo + l + 1).Prime
    · rw [if_pos h, if_pos ((isP_iff _).2 h)]
      omega
    · have h' : isP (lo + l + 1) = false := by
        cases hb : isP (lo + l + 1)
        · rfl
        · exact absurd ((isP_iff _).1 hb) h
      simp [h, h']

/-- 素数の列の検査: 各 q は素数で、直前の素数 p との間 (p, q] にある素数は q だけ。 -/
def chainP : ℕ → List ℕ → Bool
  | _, [] => true
  | p, q :: L => decide (p < q) && decide (cnt p (q - p) = 1) && isP q && chainP q L

theorem chainP_sound : ∀ (L : List ℕ) (p c : ℕ), chainP p L = true → Nat.primeCounting p = c →
    ∀ i, i < L.length → Nat.primeCounting (L.getD i 0) = c + 1 + i ∧ (L.getD i 0).Prime := by
  intro L
  induction L with
  | nil => intro p c _ _ i hi; simp at hi
  | cons q L ih =>
    intro p c h hc i hi
    simp only [chainP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hq : Nat.primeCounting q = c + 1 := by
      rw [show q = p + (q - p) by omega, pi_add, hc, h2]
    cases i with
    | zero => simpa using ⟨hq, (isP_iff q).1 h3⟩
    | succ i =>
      obtain ⟨e1, e2⟩ := ih q (c + 1) h4 hq i (by simpa using hi)
      simp only [List.getD_cons_succ]
      exact ⟨by omega, e2⟩

set_option maxRecDepth 100000 in
/-- 最初の 300 個の素数。 -/
def PL : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem PL_ok : chainP 0 PL = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PL_len : PL.length = 300 := by decide +kernel

/-- i 番目 (0 始まり) の素数は表の i 番目の値。 -/
theorem nth_eq (i : ℕ) (hi : i < 300) : Nat.nth Nat.Prime i = PL.getD i 0 := by
  obtain ⟨h1, h2⟩ := chainP_sound PL 0 0 PL_ok Nat.primeCounting_zero i (by rw [PL_len]; exact hi)
  have h3 : Nat.primeCounting (PL.getD i 0) = Nat.count Nat.Prime (PL.getD i 0) + 1 := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    rw [Nat.count_succ, if_pos h2]
  have hc : Nat.count Nat.Prime (PL.getD i 0) = i := by omega
  have h4 := Nat.nth_count h2
  rw [hc] at h4
  exact h4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 各 n に対する (n, 素因数のリスト) の表。 -/
def W : List (ℕ × List ℕ) := [
  (3, [2, 3]),
  (4, [2, 5]),
  (5, [2, 2, 2, 2, 3]),
  (6, [2, 3, 3, 5]),
  (7, [2, 3, 5, 7]),
  (8, [2, 17]),
  (9, [2, 7, 7, 7]),
  (10, [2, 3, 5, 19]),
  (11, [2, 29]),
  (12, [2, 2, 3, 13, 17]),
  (13, [2, 3, 5, 31]),
  (14, [2, 2, 3, 13, 23]),
  (15, [2, 3, 13, 29]),
  (16, [2, 3, 19, 29]),
  (17, [2, 3, 11, 43]),
  (18, [2, 59]),
  (19, [2, 3, 3, 59]),
  (20, [2, 3, 5, 61]),
  (21, [2, 2, 3, 5, 61]),
  (22, [2, 3, 37, 37]),
  (23, [2, 3, 5, 73]),
  (24, [2, 3, 5, 79]),
  (25, [2, 3, 3, 89]),
  (26, [2, 7, 13, 79]),
  (27, [2, 3, 19, 79]),
  (28, [2, 3, 29, 73]),
  (29, [2, 3, 31, 73]),
  (30, [2, 3, 5, 103]),
  (31, [2, 3, 13, 109]),
  (32, [2, 3, 19, 107]),
  (33, [2, 3, 5, 127]),
  (34, [2, 3, 37, 97]),
  (35, [2, 3, 7, 137]),
  (36, [2, 149]),
  (37, [2, 2, 3, 13, 137]),
  (38, [2, 2, 3, 67, 89]),
  (39, [2, 3, 5, 157]),
  (40, [2, 7, 7, 157]),
  (41, [2, 3, 7, 167]),
  (42, [2, 3, 37, 139]),
  (43, [2, 3, 29, 157]),
  (44, [2, 3, 79, 109]),
  (45, [2, 3, 11, 181]),
  (46, [2, 197]),
  (47, [2, 2, 3, 7, 197]),
  (48, [2, 2, 3, 17, 199]),
  (49, [2, 3, 11, 211]),
  (50, [2, 227]),
  (51, [2, 2, 11, 19, 199]),
  (52, [2, 3, 5, 229]),
  (53, [2, 239]),
  (54, [2, 3, 5, 241]),
  (55, [2, 3, 13, 239]),
  (56, [2, 3, 19, 239]),
  (57, [2, 3, 31, 233]),
  (58, [2, 269]),
  (59, [2, 3, 3, 269]),
  (60, [2, 3, 7, 269]),
  (61, [2, 2, 3, 43, 233]),
  (62, [2, 3, 5, 283]),
  (63, [2, 3, 19, 283]),
  (64, [2, 3, 37, 269]),
  (65, [2, 2, 3, 13, 293]),
  (66, [2, 3, 29, 283]),
  (67, [2, 2, 3, 7, 317]),
  (68, [2, 2, 3, 13, 317]),
  (69, [2, 3, 5, 337]),
  (70, [2, 3, 7, 337]),
  (71, [2, 2, 5, 7, 337]),
  (72, [2, 13, 13, 331]),
  (73, [2, 3, 3, 359]),
  (74, [2, 2, 3, 7, 359]),
  (75, [2, 3, 37, 337]),
  (76, [2, 2, 7, 13, 359]),
  (77, [2, 7, 7, 373]),
  (78, [2, 3, 13, 379]),
  (79, [2, 7, 13, 379]),
  (80, [2, 3, 37, 367]),
  (81, [2, 3, 5, 409]),
  (82, [2, 419]),
  (83, [2, 7, 13, 409]),
  (84, [2, 3, 19, 409]),
  (85, [2, 2, 3, 43, 389]),
  (86, [2, 3, 59, 379]),
  (87, [2, 3, 5, 439]),
  (88, [2, 3, 3, 449]),
  (89, [2, 3, 7, 449]),
  (90, [2, 2, 3, 17, 439]),
  (91, [2, 3, 5, 457]),
  (92, [2, 7, 7, 463]),
  (93, [2, 3, 3, 479]),
  (94, [2, 3, 37, 449]),
  (95, [2, 3, 3, 491]),
  (96, [2, 3, 19, 479]),
  (97, [2, 3, 37, 467]),
  (98, [2, 3, 17, 499]),
  (99, [2, 2, 7, 13, 499]),
  (100, [2, 2, 3, 13, 521]),
  (101, [2, 3, 19, 523]),
  (102, [2, 3, 11, 541]),
  (103, [2, 2, 5, 13, 541]),
  (104, [2, 3, 23, 541]),
  (105, [2, 569]),
  (106, [2, 3, 31, 541]),
  (107, [2, 3, 11, 571]),
  (108, [2, 7, 7, 577]),
  (109, [2, 3, 7, 587]),
  (110, [2, 2, 7, 19, 571]),
  (111, [2, 2, 3, 13, 587]),
  (112, [2, 2, 3, 7, 599]),
  (113, [2, 3, 11, 601]),
  (114, [2, 3, 7, 607]),
  (115, [2, 3, 19, 607]),
  (116, [2, 3, 5, 631]),
  (117, [2, 3, 19, 619]),
  (118, [2, 3, 11, 631]),
  (119, [2, 3, 29, 619]),
  (120, [2, 3, 37, 617]),
  (121, [2, 659]),
  (122, [2, 3, 229, 439]),
  (123, [2, 3, 29, 643]),
  (124, [2, 3, 5, 673]),
  (125, [2, 2, 3, 7, 677]),
  (126, [2, 7, 19, 673]),
  (127, [2, 3, 3, 701]),
  (128, [2, 3, 37, 677]),
  (129, [2, 3, 3, 719]),
  (130, [2, 3, 19, 709]),
  (131, [2, 2, 13, 13, 709]),
  (132, [2, 3, 79, 659]),
  (133, [2, 2, 3, 17, 727]),
  (134, [2, 3, 19, 733]),
  (135, [2, 3, 5, 751]),
  (136, [2, 3, 7, 757]),
  (137, [2, 7, 7, 757]),
  (138, [2, 3, 31, 751]),
  (139, [2, 3, 5, 787]),
  (140, [2, 3, 7, 797]),
  (141, [2, 3, 19, 787]),
  (142, [2, 3, 107, 709]),
  (143, [2, 3, 199, 619]),
  (144, [2, 3, 13, 809]),
  (145, [2, 3, 3, 821]),
  (146, [2, 3, 7, 827]),
  (147, [2, 2, 3, 7, 839]),
  (148, [2, 3, 23, 829]),
  (149, [2, 2, 3, 13, 839]),
  (150, [2, 3, 29, 829]),
  (151, [2, 2, 3, 7, 863]),
  (152, [2, 3, 17, 859]),
  (153, [2, 3, 19, 859]),
  (154, [2, 3, 5, 877]),
  (155, [2, 2, 3, 17, 883]),
  (156, [2, 3, 29, 877]),
  (157, [2, 3, 3, 911]),
  (158, [2, 3, 5, 919]),
  (159, [2, 3, 3, 929]),
  (160, [2, 3, 29, 907]),
  (161, [2, 3, 31, 911]),
  (162, [2, 7, 7, 937]),
  (163, [2, 2, 3, 7, 953]),
  (164, [2, 3, 19, 947]),
  (165, [2, 3, 19, 953]),
  (166, [2, 3, 59, 919]),
  (167, [2, 3, 19, 967]),
  (168, [2, 2, 3, 13, 977]),
  (169, [2, 3, 13, 991]),
  (170, [2, 3, 79, 929]),
  (171, [2, 3, 23, 991]),
  (172, [2, 3, 7, 1009]),
  (173, [2, 7, 13, 1009]),
  (174, [2, 2, 3, 7, 1019]),
  (175, [2, 3, 3, 1031]),
  (176, [2, 3, 31, 1013]),
  (177, [2, 2, 3, 5, 1039]),
  (178, [2, 3, 7, 1049]),
  (179, [2, 2, 3, 5, 1051]),
  (180, [2, 3, 13, 1051]),
  (181, [2, 3, 373, 709]),
  (182, [2, 3, 17, 1069]),
  (183, [2, 2, 3, 17, 1069]),
  (184, [2, 3, 41, 1051]),
  (185, [2, 3, 5, 1093]),
  (186, [2, 7, 7, 1093]),
  (187, [2, 3, 43, 1069]),
  (188, [2, 2, 3, 13, 1103]),
  (189, [2, 3, 31, 1093]),
  (190, [2, 2, 7, 11, 1129]),
  (191, [2, 2, 7, 13, 1129]),
  (192, [2, 3, 5, 1153]),
  (193, [2, 3, 37, 1129]),
  (194, [2, 3, 89, 1087]),
  (195, [2, 3, 19, 1163]),
  (196, [2, 3, 59, 1129]),
  (197, [2, 3, 79, 1117]),
  (198, [2, 2, 3, 19, 1187]),
  (199, [2, 3, 19, 1193]),
  (200, [2, 2, 7, 11, 1201]),
  (201, [2, 7, 7, 1213]),
  (202, [2, 2, 7, 19, 1201]),
  (203, [2, 2, 3, 7, 1223]),
  (204, [2, 2, 3, 11, 1231]),
  (205, [2, 3, 5, 1249]),
  (206, [2, 13, 13, 1249]),
  (207, [2, 1277]),
  (208, [2, 7, 37, 1237]),
  (209, [2, 3, 5, 1279]),
  (210, [2, 3, 7, 1279]),
  (211, [2, 3, 3, 1289]),
  (212, [2, 3, 5, 1291]),
  (213, [2, 2, 3, 7, 1289]),
  (214, [2, 7, 19, 1279]),
  (215, [2, 3, 11, 1303]),
  (216, [2, 2, 3, 7, 1307]),
  (217, [2, 3, 31, 1291]),
  (218, [2, 3, 29, 1327]),
  (219, [2, 3, 59, 1303]),
  (220, [2, 3, 139, 1229]),
  (221, [2, 3, 409, 967]),
  (222, [2, 2, 3, 11, 1381]),
  (223, [2, 3, 37, 1367]),
  (224, [2, 3, 499, 919]),
  (225, [2, 7, 19, 1399]),
  (226, [2, 1427]),
  (227, [2, 3, 5, 1423]),
  (228, [2, 7, 7, 1423]),
  (229, [2, 3, 13, 1429]),
  (230, [2, 3, 17, 1429]),
  (231, [2, 2, 3, 17, 1429]),
  (232, [2, 3, 7, 1447]),
  (233, [2, 3, 19, 1447]),
  (234, [2, 3, 17, 1459]),
  (235, [2, 3, 19, 1459]),
  (236, [2, 3, 11, 1471]),
  (237, [2, 1487]),
  (238, [2, 2, 3, 3, 1483]),
  (239, [2, 3, 11, 1483]),
  (240, [2, 3, 19, 1487]),
  (241, [2, 3, 29, 1489]),
  (242, [2, 3, 127, 1399]),
  (243, [2, 2, 3, 53, 1483]),
  (244, [2, 2, 3, 11, 1531]),
  (245, [2, 3, 5, 1543]),
  (246, [2, 3, 5, 1549]),
  (247, [2, 3, 3, 1559]),
  (248, [2, 3, 7, 1559]),
  (249, [2, 3, 31, 1543]),
  (250, [2, 3, 29, 1549]),
  (251, [2, 3, 13, 1579]),
  (252, [2, 3, 29, 1567]),
  (253, [2, 3, 43, 1559]),
  (254, [2, 3, 3, 1601]),
  (255, [2, 3, 29, 1579]),
  (256, [2, 3, 17, 1597]),
  (257, [2, 2, 3, 17, 1597]),
  (258, [2, 2, 3, 7, 1613]),
  (259, [2, 3, 19, 1613]),
  (260, [2, 2, 13, 13, 1627]),
  (261, [2, 3, 229, 1429]),
  (262, [2, 3, 61, 1601]),
  (263, [2, 1667]),
  (264, [2, 2, 7, 13, 1669]),
  (265, [2, 3, 83, 1609]),
  (266, [2, 3, 37, 1657]),
  (267, [2, 7, 7, 1693]),
  (268, [2, 19, 31, 1669]),
  (269, [2, 2, 7, 13, 1699]),
  (270, [2, 3, 29, 1699]),
  (271, [2, 3, 37, 1699]),
  (272, [2, 2, 3, 7, 1733]),
  (273, [2, 2, 3, 5, 1741]),
  (274, [2, 3, 7, 1747]),
  (275, [2, 2, 3, 17, 1753]),
  (276, [2, 3, 19, 1759]),
  (277, [2, 3, 23, 1759]),
  (278, [2, 3, 7, 1777]),
  (279, [2, 3, 37, 1759]),
  (280, [2, 3, 19, 1787]),
  (281, [2, 3, 29, 1789]),
  (282, [2, 3, 37, 1789]),
  (283, [2, 3, 11, 1831]),
  (284, [2, 3, 109, 1747]),
  (285, [2, 2, 3, 13, 1847]),
  (286, [2, 3, 79, 1787]),
  (287, [2, 3, 199, 1669]),
  (288, [2, 3, 11, 1861]),
  (289, [2, 2, 3, 5, 1867]),
  (290, [2, 3, 11, 1873]),
  (291, [2, 3, 7, 1889]),
  (292, [2, 3, 13, 1889]),
  (293, [2, 2, 3, 17, 1889]),
  (294, [2, 3, 139, 1787]),
  (295, [2, 2, 3, 19, 1907]),
  (296, [2, 3, 11, 1933]),
  (297, [2, 1949]),
  (298, [2, 2, 7, 13, 1949]),
  (299, [2, 3, 23, 1951]),
  (300, [2, 3, 31, 1951])]

/-- 1 行の検査。 -/
def okE : ℕ × List ℕ → Bool
  | (n, fs) => decide (2 ≤ fs.length) && fs.all isP && decide (n - 1 < 300) &&
    decide (fs.sum = PL.getD (n - 1) 0) && isP (fs.prod + PL.getD (n - 1) 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W_fst : W.map Prod.fst = List.range' 3 298 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W_ok : W.all okE = true := by decide +kernel

theorem two_le_prod : ∀ l : List ℕ, l ≠ [] → (∀ q ∈ l, q.Prime) → 2 ≤ l.prod
  | [], h, _ => absurd rfl h
  | [q], _, hp => by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact (hp q (by simp)).two_le
  | q :: r :: l, _, hp => by
    rw [List.prod_cons]
    have h1 := (hp q (by simp)).two_le
    have h2 := two_le_prod (r :: l) (by simp) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    nlinarith

theorem mem_of_ok {n : ℕ} {fs : List ℕ} (h : okE (n, fs) = true) :
    1 < fs.prod ∧ ¬ fs.prod.Prime ∧ sopfr fs.prod = Nat.nth Nat.Prime (n - 1) ∧
      (fs.prod + Nat.nth Nat.Prime (n - 1)).Prime := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp : ∀ q ∈ fs, q.Prime := fun q hq => (isP_iff q).1 (h2 q hq)
  rw [nth_eq (n - 1) h3]
  match fs, h1, hp with
  | q :: r :: l, _, hp =>
    have hq := (hp q (by simp)).two_le
    have hr := two_le_prod (r :: l) (by simp) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    refine ⟨by rw [List.prod_cons]; nlinarith, ?_, ?_, (isP_iff _).1 h5⟩
    · rw [List.prod_cons]
      exact Nat.not_prime_mul (by omega) (by omega)
    · unfold sopfr
      rw [← h4]
      exact ((Nat.primeFactorsList_unique rfl hp).sum_eq).symm

end OMA.A346501H1

open OMA.S_oeis_a346501 OMA.A346501H1 in
theorem OMA.solution : OMA.R_oeis_a346501_R1.H1 := by
  intro n hn hle
  have hmem : n ∈ W.map Prod.fst := by
    rw [W_fst, List.mem_range']
    exact ⟨n - 3, by omega, by omega⟩
  obtain ⟨⟨n', fs⟩, hw, hm⟩ := List.mem_map.1 hmem
  simp only at hm
  subst hm
  have hok : okE (n', fs) = true := List.all_eq_true.1 W_ok _ hw
  have hne : {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ sopfr k = Nat.nth Nat.Prime (n' - 1) ∧
      (k + Nat.nth Nat.Prime (n' - 1)).Prime}.Nonempty := ⟨fs.prod, mem_of_ok hok⟩
  have := Nat.sInf_mem hne
  unfold a
  exact lt_trans Nat.zero_lt_one this.1
