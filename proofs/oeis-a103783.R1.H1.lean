import OMAReductions.R_oeis_a103783_R1

-- Step oeis-a103783.R1.H1: hypothesis H1 of reduction oeis-a103783.R1
-- Credit: @ToshikiShimizu

open OMA.S_oeis_a103783

namespace OMA.P_oeis_a103783_R1_H1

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
private lemma p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_succ p1 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k; norm_num)
private lemma p3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_succ p2 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k; norm_num)
private lemma p4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_succ p3 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_succ p4 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k; norm_num)
private lemma p6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_succ p5 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_succ p6 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k; norm_num)
private lemma p8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_succ p7 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)
private lemma p9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_succ p8 (by norm_num) (by omega) (by intro k h1 h2; interval_cases k <;> norm_num)

private lemma prim_3 : primorial 3 = 6 := by decide
private lemma prim_5 : primorial 5 = 30 := by decide
private lemma prim_7 : primorial 7 = 210 := by decide
private lemma prim_11 : primorial 11 = 2310 := by decide
private lemma prim_13 : primorial 13 = 30030 := by decide
private lemma prim_17 : primorial 17 = 510510 := by decide
private lemma prim_19 : primorial 19 = 9699690 := by decide
private lemma prim_23 : primorial 23 = 223092870 := by decide
private lemma prim_29 : primorial 29 = 6469693230 := by decide

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powMod fuel ((a * a) % m) (e / 2) m
      if e % 2 = 0 then half else (a * half) % m

private lemma powMod_cast (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    ((powMod fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing a e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [powMod]
  | succ fuel ih =>
    simp only [powMod]
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih ((a * a) % m) (e / 2) hlt]
      have hcast : (((a * a) % m : ℕ) : ZMod m) = (a : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod]; push_cast; ring
      rw [hcast, ← pow_mul, show 2 * (e / 2) = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih ((a * a) % m) (e / 2) hlt]
      have hcast : (((a * a) % m : ℕ) : ZMod m) = (a : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod]; push_cast; ring
      rw [hcast, ← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

private lemma zmod_pow_eq_one (fuel a e m : ℕ) (he : e < 2 ^ fuel)
    (h : powMod fuel a e m = 1) : (a : ZMod m) ^ e = 1 := by
  rw [← powMod_cast fuel a e m he, h]
  simp

private lemma zmod_pow_ne_one (fuel a e m : ℕ) (hm : 1 < m) (he : e < 2 ^ fuel)
    (h1 : powMod fuel a e m < m) (h2 : powMod fuel a e m ≠ 1) : (a : ZMod m) ^ e ≠ 1 := by
  rw [← powMod_cast fuel a e m he]
  intro heq
  have hval := congrArg ZMod.val heq
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_one] at hval
  exact h2 hval

private lemma prime_41829913 : Nat.Prime 41829913 := by
  apply lucas_primality 41829913 (5 : ZMod 41829913)
  · exact zmod_pow_eq_one 30 5 41829912 41829913 (by norm_num) (by decide)
  · intro q hq hdvd
    have hfac : (41829913 - 1 : ℕ) = 2 ^ 3 * 3 ^ 3 * 31 * 6247 := by norm_num
    rw [hfac] at hdvd
    have h6247 : Nat.Prime 6247 := by norm_num
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 6247 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h4
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · rcases hq.dvd_mul.mp h2 with h2a | h2b
          · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2a)
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2b)
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq h6247).mp h4
    rcases hq_mem with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one 30 5 ((41829913 - 1) / 2) 41829913 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 30 5 ((41829913 - 1) / 3) 41829913 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 30 5 ((41829913 - 1) / 31) 41829913 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 30 5 ((41829913 - 1) / 6247) 41829913 (by omega) (by norm_num) (by decide) (by decide)

private lemma prime_669278609 : Nat.Prime 669278609 := by
  apply lucas_primality 669278609 (3 : ZMod 669278609)
  · exact zmod_pow_eq_one 35 3 669278608 669278609 (by norm_num) (by decide)
  · intro q hq hdvd
    have hfac : (669278609 - 1 : ℕ) = 2 ^ 4 * 41829913 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 41829913 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h1)
      · right; exact (Nat.prime_dvd_prime_iff_eq hq prime_41829913).mp h2
    rcases hq_mem with rfl | rfl
    · exact zmod_pow_ne_one 35 3 ((669278609 - 1) / 2) 669278609 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 35 3 ((669278609 - 1) / 41829913) 669278609 (by omega) (by norm_num) (by decide) (by decide)

private lemma prime_8794327 : Nat.Prime 8794327 := by
  apply lucas_primality 8794327 (3 : ZMod 8794327)
  · exact zmod_pow_eq_one 30 3 8794326 8794327 (by norm_num) (by decide)
  · intro q hq hdvd
    have hfac : (8794327 - 1 : ℕ) = 2 * 3 * 23 * 63727 := by norm_num
    rw [hfac] at hdvd
    have h63727 : Nat.Prime 63727 := by norm_num
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 63727 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h4
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · rcases hq.dvd_mul.mp h2 with h2a | h2b
          · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2a
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2b
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq h63727).mp h4
    rcases hq_mem with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one 30 3 ((8794327 - 1) / 2) 8794327 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 30 3 ((8794327 - 1) / 3) 8794327 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 30 3 ((8794327 - 1) / 23) 8794327 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 30 3 ((8794327 - 1) / 63727) 8794327 (by omega) (by norm_num) (by decide) (by decide)

private lemma prime_38818159379 : Nat.Prime 38818159379 := by
  apply lucas_primality 38818159379 (2 : ZMod 38818159379)
  · exact zmod_pow_eq_one 40 2 38818159378 38818159379 (by norm_num) (by decide)
  · intro q hq hdvd
    have hfac : (38818159379 - 1 : ℕ) = 2 * 2207 * 8794327 := by norm_num
    rw [hfac] at hdvd
    have h2207 : Nat.Prime 2207 := by norm_num
    have hq_mem : q = 2 ∨ q = 2207 ∨ q = 8794327 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h3
      · rcases hq.dvd_mul.mp h1 with h2a | h2b
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2a
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq h2207).mp h2b
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_8794327).mp h3
    rcases hq_mem with rfl | rfl | rfl
    · exact zmod_pow_ne_one 40 2 ((38818159379 - 1) / 2) 38818159379 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 40 2 ((38818159379 - 1) / 2207) 38818159379 (by omega) (by norm_num) (by decide) (by decide)
    · exact zmod_pow_ne_one 40 2 ((38818159379 - 1) / 8794327) 38818159379 (by omega) (by norm_num) (by decide) (by decide)

end OMA.P_oeis_a103783_R1_H1

theorem OMA.solution : OMA.R_oeis_a103783_R1.H1 := by
  intro k hk2 hk10
  interval_cases k
  · refine ⟨1, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p1]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p1, OMA.P_oeis_a103783_R1_H1.prim_3]; norm_num
  · refine ⟨1, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p2]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p2, OMA.P_oeis_a103783_R1_H1.prim_5]; norm_num
  · refine ⟨2, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p3]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p3, OMA.P_oeis_a103783_R1_H1.prim_7]; norm_num
  · refine ⟨1, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p4]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p4, OMA.P_oeis_a103783_R1_H1.prim_11]; norm_num
  · refine ⟨1, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p5]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p5, OMA.P_oeis_a103783_R1_H1.prim_13]; norm_num
  · refine ⟨2, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p6]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p6, OMA.P_oeis_a103783_R1_H1.prim_17]; norm_num
  · refine ⟨2, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p7]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p7, OMA.P_oeis_a103783_R1_H1.prim_19]; norm_num
  · refine ⟨3, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p8]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p8, OMA.P_oeis_a103783_R1_H1.prim_23]
      exact OMA.P_oeis_a103783_R1_H1.prime_669278609
  · refine ⟨6, by omega, ?_, ?_⟩
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p9]; norm_num
    · rw [pr, OMA.P_oeis_a103783_R1_H1.p9, OMA.P_oeis_a103783_R1_H1.prim_29]
      exact OMA.P_oeis_a103783_R1_H1.prime_38818159379
