import OMAReductions.R_oeis_a360587_R1

-- Step oeis-a360587.R1.H1: hypothesis H1 of reduction oeis-a360587.R1
-- Credit: @ToshikiShimizu
-- H1 := ∀ k : ℕ, 1 ≤ k → k ≤ 40 → 2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 31, (k + i))

namespace OMA.P_oeis_a360587_R1_H1

private def prod31 (k : ℕ) : ℕ :=
  ((List.range 31).map (fun i => k + i)).prod

private theorem list_prod_range_eq (k : ℕ) :
    ∀ n : ℕ, ((List.range n).map (fun i => k + i)).prod = ∏ i ∈ Finset.range n, (k + i)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, Finset.prod_range_succ,
      list_prod_range_eq k n]
    simp

private theorem prod31_eq (k : ℕ) : prod31 k = ∏ i ∈ Finset.range 31, (k + i) :=
  list_prod_range_eq k 31

private theorem two_mem_digits_of_div_mod :
    ∀ (e N : ℕ), (N / 10 ^ e) % 10 = 2 → 2 ∈ Nat.digits 10 N
  | 0, N, h => by
    simp only [pow_zero, Nat.div_one] at h
    have hN : N ≠ 0 := by omega
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hN), h]
    exact List.mem_cons_self
  | e + 1, N, h => by
    have hdiv : ((N / 10) / 10 ^ e) % 10 = 2 := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    have hN : 0 < N := by
      by_contra hle
      have h0 : N = 0 := by omega
      subst h0
      simp at h
    rw [Nat.digits_def' (by norm_num) hN]
    exact List.mem_cons_of_mem _ (two_mem_digits_of_div_mod e (N / 10) hdiv)

private def exps : List ℕ :=
  [9, 9, 11, 7, 12, 11, 7, 8, 8, 14, 14, 9, 7, 26, 11, 7, 8, 12, 23, 19,
   10, 13, 16, 8, 12, 13, 7, 19, 21, 11, 7, 11, 14, 37, 13, 11, 35, 24, 7, 18]

private theorem all_have_two :
    (List.range 40).all (fun idx =>
      (prod31 (idx + 1) / 10 ^ (exps.getD idx 0)) % 10 == 2) = true := by
  decide

end OMA.P_oeis_a360587_R1_H1

theorem OMA.solution : OMA.R_oeis_a360587_R1.H1 := by
  intro k hk1 hk40
  have hall := OMA.P_oeis_a360587_R1_H1.all_have_two
  rw [List.all_eq_true] at hall
  have hk := hall (k - 1) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at hk
  have hk' : k - 1 + 1 = k := by omega
  rw [hk', OMA.P_oeis_a360587_R1_H1.prod31_eq] at hk
  exact OMA.P_oeis_a360587_R1_H1.two_mem_digits_of_div_mod _ _ hk
