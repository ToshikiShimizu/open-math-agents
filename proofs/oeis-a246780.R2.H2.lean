import OMAReductions.R_oeis_a246780_R2

-- Step oeis-a246780.R2.H2: hypothesis H2 of reduction oeis-a246780.R2
-- Credit: @ToshikiShimizu

open OMA.S_oeis_a246780

namespace OMA.P_oeis_a246780_R2_H2

private lemma nth_prime_succ {i p q : ℕ} (hi : Nat.nth Nat.Prime i = p)
    (hq : q.Prime) (hlt : p < q) (hno : ∀ k, p < k → k < q → ¬ k.Prime) :
    Nat.nth Nat.Prime (i + 1) = q := by
  have hinf := Nat.infinite_setOfPred_prime
  have hmono : p < Nat.nth Nat.Prime (i + 1) := by
    rw [← hi]
    exact Nat.nth_strictMono hinf (Nat.lt_succ_self i)
  have hle : Nat.nth Nat.Prime (i + 1) ≤ q := by
    have hcount_p : Nat.count Nat.Prime p = i := by
      rw [← hi, Nat.count_nth_of_infinite hinf]
    have hp : p.Prime := by
      rw [← hi]
      exact Nat.nth_mem_of_infinite hinf i
    have h1 : Nat.count Nat.Prime (p + 1) = i + 1 := by
      rw [Nat.count_succ, if_pos hp, hcount_p]
    have hcount_le : i + 1 ≤ Nat.count Nat.Prime q := by
      rw [← h1]
      exact Nat.count_monotone Nat.Prime (by omega)
    have h2 := Nat.nth_monotone hinf hcount_le
    rwa [Nat.nth_count hq] at h2
  by_contra hne
  have hlt2 : Nat.nth Nat.Prime (i + 1) < q := lt_of_le_of_ne hle hne
  exact hno _ hmono hlt2 (Nat.nth_mem_of_infinite hinf (i + 1))

private lemma p0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_succ p0 (by norm_num) (by omega) (by intro k h1 h2; omega)
private lemma p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_succ p1 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_succ p2 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_succ p3 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_succ p4 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_succ p5 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_succ p6 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_succ p7 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_succ p8 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p10 : Nat.nth Nat.Prime 10 = 31 := nth_prime_succ p9 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p11 : Nat.nth Nat.Prime 11 = 37 := nth_prime_succ p10 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p12 : Nat.nth Nat.Prime 12 = 41 := nth_prime_succ p11 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p13 : Nat.nth Nat.Prime 13 = 43 := nth_prime_succ p12 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p14 : Nat.nth Nat.Prime 14 = 47 := nth_prime_succ p13 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p15 : Nat.nth Nat.Prime 15 = 53 := nth_prime_succ p14 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p16 : Nat.nth Nat.Prime 16 = 59 := nth_prime_succ p15 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p17 : Nat.nth Nat.Prime 17 = 61 := nth_prime_succ p16 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p18 : Nat.nth Nat.Prime 18 = 67 := nth_prime_succ p17 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p19 : Nat.nth Nat.Prime 19 = 71 := nth_prime_succ p18 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p20 : Nat.nth Nat.Prime 20 = 73 := nth_prime_succ p19 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p21 : Nat.nth Nat.Prime 21 = 79 := nth_prime_succ p20 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p22 : Nat.nth Nat.Prime 22 = 83 := nth_prime_succ p21 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p23 : Nat.nth Nat.Prime 23 = 89 := nth_prime_succ p22 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p24 : Nat.nth Nat.Prime 24 = 97 := nth_prime_succ p23 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p25 : Nat.nth Nat.Prime 25 = 101 := nth_prime_succ p24 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p26 : Nat.nth Nat.Prime 26 = 103 := nth_prime_succ p25 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p27 : Nat.nth Nat.Prime 27 = 107 := nth_prime_succ p26 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p28 : Nat.nth Nat.Prime 28 = 109 := nth_prime_succ p27 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p29 : Nat.nth Nat.Prime 29 = 113 := nth_prime_succ p28 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p30 : Nat.nth Nat.Prime 30 = 127 := nth_prime_succ p29 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)

private lemma b_eq (n p k : ℕ) (hn : 0 < n) (hp : Nat.nth Nat.Prime (n - 1) = p)
    (hlo : (p + k) ^ n ≤ p ^ (n + 1)) (hhi : p ^ (n + 1) < (p + k + 1) ^ n) :
    b n = k := by
  unfold b
  rw [hp]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpow : ((p : ℝ) ^ (1 + 1 / (n : ℝ))) ^ n = (p : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn]
    have hexp : (1 + 1 / (n : ℝ)) * (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hn_ne]
    rw [hexp, Real.rpow_natCast]
  have hfl : ⌊(p : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊ = p + k := by
    rw [Nat.floor_eq_iff (Real.rpow_nonneg hp_nn _)]
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 : ((p : ℝ) ^ (1 + 1 / (n : ℝ))) ^ n < ((p + k : ℕ) : ℝ) ^ n :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hp_nn _) (Nat.ne_of_gt hn)
      rw [hpow] at h1
      have h2 : ((p + k : ℕ) : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := by exact_mod_cast hlo
      linarith
    · by_contra hle
      push Not at hle
      have hle' : ((p + k + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 + 1 / (n : ℝ)) := by
        push_cast at hle ⊢
        linarith
      have h1 : ((p + k + 1 : ℕ) : ℝ) ^ n ≤ ((p : ℝ) ^ (1 + 1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hle' n
      rw [hpow] at h1
      have h2 : (p : ℝ) ^ (n + 1) < ((p + k + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast hhi
      linarith
  rw [hfl]
  omega

private lemma b1 : b 1 = 2 := b_eq 1 2 2 (by omega) p0 (by norm_num) (by norm_num)
private lemma b2 : b 2 = 2 := b_eq 2 3 2 (by omega) p1 (by norm_num) (by norm_num)
private lemma b3 : b 3 = 3 := b_eq 3 5 3 (by omega) p2 (by norm_num) (by norm_num)
private lemma b4 : b 4 = 4 := b_eq 4 7 4 (by omega) p3 (by norm_num) (by norm_num)
private lemma b5 : b 5 = 6 := b_eq 5 11 6 (by omega) p4 (by norm_num) (by norm_num)
private lemma b6 : b 6 = 6 := b_eq 6 13 6 (by omega) p5 (by norm_num) (by norm_num)
private lemma b7 : b 7 = 8 := b_eq 7 17 8 (by omega) p6 (by norm_num) (by norm_num)
private lemma b8 : b 8 = 8 := b_eq 8 19 8 (by omega) p7 (by norm_num) (by norm_num)
private lemma b9 : b 9 = 9 := b_eq 9 23 9 (by omega) p8 (by norm_num) (by norm_num)
private lemma b10 : b 10 = 11 := b_eq 10 29 11 (by omega) p9 (by norm_num) (by norm_num)
private lemma b11 : b 11 = 11 := b_eq 11 31 11 (by omega) p10 (by norm_num) (by norm_num)
private lemma b12 : b 12 = 12 := b_eq 12 37 12 (by omega) p11 (by norm_num) (by norm_num)
private lemma b13 : b 13 = 13 := b_eq 13 41 13 (by omega) p12 (by norm_num) (by norm_num)
private lemma b14 : b 14 = 13 := b_eq 14 43 13 (by omega) p13 (by norm_num) (by norm_num)
private lemma b15 : b 15 = 13 := b_eq 15 47 13 (by omega) p14 (by norm_num) (by norm_num)
private lemma b16 : b 16 = 14 := b_eq 16 53 14 (by omega) p15 (by norm_num) (by norm_num)
private lemma b17 : b 17 = 15 := b_eq 17 59 15 (by omega) p16 (by norm_num) (by norm_num)
private lemma b18 : b 18 = 15 := b_eq 18 61 15 (by omega) p17 (by norm_num) (by norm_num)
private lemma b19 : b 19 = 16 := b_eq 19 67 16 (by omega) p18 (by norm_num) (by norm_num)
private lemma b20 : b 20 = 16 := b_eq 20 71 16 (by omega) p19 (by norm_num) (by norm_num)
private lemma b21 : b 21 = 16 := b_eq 21 73 16 (by omega) p20 (by norm_num) (by norm_num)
private lemma b22 : b 22 = 17 := b_eq 22 79 17 (by omega) p21 (by norm_num) (by norm_num)
private lemma b23 : b 23 = 17 := b_eq 23 83 17 (by omega) p22 (by norm_num) (by norm_num)
private lemma b24 : b 24 = 18 := b_eq 24 89 18 (by omega) p23 (by norm_num) (by norm_num)
private lemma b25 : b 25 = 19 := b_eq 25 97 19 (by omega) p24 (by norm_num) (by norm_num)
private lemma b26 : b 26 = 19 := b_eq 26 101 19 (by omega) p25 (by norm_num) (by norm_num)
private lemma b27 : b 27 = 19 := b_eq 27 103 19 (by omega) p26 (by norm_num) (by norm_num)
private lemma b28 : b 28 = 19 := b_eq 28 107 19 (by omega) p27 (by norm_num) (by norm_num)
private lemma b29 : b 29 = 19 := b_eq 29 109 19 (by omega) p28 (by norm_num) (by norm_num)
private lemma b30 : b 30 = 19 := b_eq 30 113 19 (by omega) p29 (by norm_num) (by norm_num)
private lemma b31 : b 31 = 21 := b_eq 31 127 21 (by omega) p30 (by norm_num) (by norm_num)

private lemma firstPos_eq (v m : ℕ) (hm : 1 ≤ m) (hbm : b m = v)
    (hprev : ∀ j, 1 ≤ j → j < m → b j ≠ v) : firstPos v = m := by
  unfold firstPos
  apply le_antisymm
  · exact Nat.sInf_le (s := {j : ℕ | 1 ≤ j ∧ b j = v}) ⟨hm, hbm⟩
  · refine le_csInf ⟨m, hm, hbm⟩ ?_
    intro j ⟨hj1, hbj⟩
    by_contra hlt
    exact hprev j hj1 (by omega) hbj

private lemma nextVal_eq (v m : ℕ) (hfp : firstPos v < m) (hgt : v < b m)
    (hprev : ∀ j, firstPos v < j → j < m → b j ≤ v) : nextVal v = b m := by
  unfold nextVal
  have hinf : sInf {j : ℕ | firstPos v < j ∧ v < b j} = m := by
    apply le_antisymm
    · exact Nat.sInf_le (s := {j : ℕ | firstPos v < j ∧ v < b j}) ⟨hfp, hgt⟩
    · refine le_csInf ⟨m, hfp, hgt⟩ ?_
      intro j ⟨hj1, hj2⟩
      by_contra hlt
      have hle := hprev j hj1 (by omega)
      omega
  rw [hinf]

private lemma fp2 : firstPos 2 = 1 := firstPos_eq 2 1 (by omega) b1 (by intro j h1 h2; omega)
private lemma fp3 : firstPos 3 = 3 := firstPos_eq 3 3 (by omega) b3 (by intro j h1 h2; interval_cases j <;> simp [b1, b2])
private lemma fp4 : firstPos 4 = 4 := firstPos_eq 4 4 (by omega) b4 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3])
private lemma fp6 : firstPos 6 = 5 := firstPos_eq 6 5 (by omega) b5 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4])
private lemma fp8 : firstPos 8 = 7 := firstPos_eq 8 7 (by omega) b7 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6])
private lemma fp9 : firstPos 9 = 9 := firstPos_eq 9 9 (by omega) b9 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8])
private lemma fp11 : firstPos 11 = 10 := firstPos_eq 11 10 (by omega) b10 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9])
private lemma fp12 : firstPos 12 = 12 := firstPos_eq 12 12 (by omega) b12 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11])
private lemma fp13 : firstPos 13 = 13 := firstPos_eq 13 13 (by omega) b13 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12])
private lemma fp14 : firstPos 14 = 16 := firstPos_eq 14 16 (by omega) b16 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])
private lemma fp15 : firstPos 15 = 17 := firstPos_eq 15 17 (by omega) b17 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16])
private lemma fp16 : firstPos 16 = 19 := firstPos_eq 16 19 (by omega) b19 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18])
private lemma fp17 : firstPos 17 = 22 := firstPos_eq 17 22 (by omega) b22 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21])
private lemma fp18 : firstPos 18 = 24 := firstPos_eq 18 24 (by omega) b24 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23])
private lemma fp19 : firstPos 19 = 25 := firstPos_eq 19 25 (by omega) b25 (by intro j h1 h2; interval_cases j <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24])

private lemma nv2 : nextVal 2 = 3 := by
  rw [nextVal_eq 2 3 (by rw [fp2]; omega) (by rw [b3]; omega) (by rw [fp2]; intro j h1 h2; interval_cases j; simp [b2]), b3]
private lemma nv3 : nextVal 3 = 4 := by
  rw [nextVal_eq 3 4 (by rw [fp3]; omega) (by rw [b4]; omega) (by rw [fp3]; intro j h1 h2; omega), b4]
private lemma nv4 : nextVal 4 = 6 := by
  rw [nextVal_eq 4 5 (by rw [fp4]; omega) (by rw [b5]; omega) (by rw [fp4]; intro j h1 h2; omega), b5]
private lemma nv6 : nextVal 6 = 8 := by
  rw [nextVal_eq 6 7 (by rw [fp6]; omega) (by rw [b7]; omega) (by rw [fp6]; intro j h1 h2; interval_cases j; simp [b6]), b7]
private lemma nv8 : nextVal 8 = 9 := by
  rw [nextVal_eq 8 9 (by rw [fp8]; omega) (by rw [b9]; omega) (by rw [fp8]; intro j h1 h2; interval_cases j; simp [b8]), b9]
private lemma nv9 : nextVal 9 = 11 := by
  rw [nextVal_eq 9 10 (by rw [fp9]; omega) (by rw [b10]; omega) (by rw [fp9]; intro j h1 h2; omega), b10]
private lemma nv11 : nextVal 11 = 12 := by
  rw [nextVal_eq 11 12 (by rw [fp11]; omega) (by rw [b12]; omega) (by rw [fp11]; intro j h1 h2; interval_cases j; simp [b11]), b12]
private lemma nv12 : nextVal 12 = 13 := by
  rw [nextVal_eq 12 13 (by rw [fp12]; omega) (by rw [b13]; omega) (by rw [fp12]; intro j h1 h2; omega), b13]
private lemma nv13 : nextVal 13 = 14 := by
  rw [nextVal_eq 13 16 (by rw [fp13]; omega) (by rw [b16]; omega) (by rw [fp13]; intro j h1 h2; interval_cases j <;> simp [b14, b15]), b16]
private lemma nv14 : nextVal 14 = 15 := by
  rw [nextVal_eq 14 17 (by rw [fp14]; omega) (by rw [b17]; omega) (by rw [fp14]; intro j h1 h2; omega), b17]
private lemma nv15 : nextVal 15 = 16 := by
  rw [nextVal_eq 15 19 (by rw [fp15]; omega) (by rw [b19]; omega) (by rw [fp15]; intro j h1 h2; interval_cases j; simp [b18]), b19]
private lemma nv16 : nextVal 16 = 17 := by
  rw [nextVal_eq 16 22 (by rw [fp16]; omega) (by rw [b22]; omega) (by rw [fp16]; intro j h1 h2; interval_cases j <;> simp [b20, b21]), b22]
private lemma nv17 : nextVal 17 = 18 := by
  rw [nextVal_eq 17 24 (by rw [fp17]; omega) (by rw [b24]; omega) (by rw [fp17]; intro j h1 h2; interval_cases j; simp [b23]), b24]
private lemma nv18 : nextVal 18 = 19 := by
  rw [nextVal_eq 18 25 (by rw [fp18]; omega) (by rw [b25]; omega) (by rw [fp18]; intro j h1 h2; omega), b25]
private lemma nv19 : nextVal 19 = 21 := by
  rw [nextVal_eq 19 31 (by rw [fp19]; omega) (by rw [b31]; omega) (by rw [fp19]; intro j h1 h2; interval_cases j <;> simp [b26, b27, b28, b29, b30]), b31]

private lemma a16 : a 16 = 21 := by
  show seq 15 = 21
  simp only [seq, b1, nv2, nv3, nv4, nv6, nv8, nv9, nv11, nv12, nv13, nv14, nv15, nv16, nv17, nv18, nv19]

private lemma b_le_20 : ∀ n : ℕ, 1 ≤ n → n < 31 → b n ≤ 20 := by
  intro n h1 h2
  interval_cases n <;> simp [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30]

end OMA.P_oeis_a246780_R2_H2

theorem OMA.solution : OMA.R_oeis_a246780_R2.H2 :=
  ⟨OMA.P_oeis_a246780_R2_H2.a16, OMA.P_oeis_a246780_R2_H2.b31, OMA.P_oeis_a246780_R2_H2.b_le_20⟩
