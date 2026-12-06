import OMAReductions.R_oeis_a257313_R1_H1_R1

-- Step oeis-a257313.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a257313.R1.H1.R1
-- Credit: @ToshikiShimizu
-- H2 := ∀ n ≥ 2, ∀ p : ℕ, p.Prime → 1 < Nat.gcd (p + 8) (a n) → (∀ k ≥ 1, a k ≠ p + 8) → a (n + 1) ≤ p + 8

namespace OMA.P_oeis_a257313_R1_H1_R1_H2

open OMA.S_oeis_a257313

private lemma L_length (k : ℕ) : (L k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [L, ih]

private lemma L_getD_prefix {k m i : ℕ} (hkm : k ≤ m) (hi : i < k + 2) :
    (L k).getD i 0 = (L m).getD i 0 := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; rfl
    · have hle : k ≤ m := by omega
      rw [ih hle]
      simp only [L]
      have hlen : (L m).length = m + 2 := L_length m
      have him : i < (L m).length := by omega
      rw [List.getD_eq_getElem _ _ him,
        List.getD_eq_getElem _ _ (by simp [hlen]; omega),
        List.getElem_append_left him]

private lemma getLastD_eq_getD_pred : ∀ (l : List ℕ) (_ : l ≠ []) (d0 d1 : ℕ),
    l.getLastD d1 = l.getD (l.length - 1) d0
  | [], h, _, _ => absurd rfl h
  | [x], _, _, _ => by simp [List.getLastD]
  | x :: y :: ys, _, d0, _ => by
    change (y :: ys).getLastD x = (x :: y :: ys).getD ((y :: ys).length) d0
    rw [getLastD_eq_getD_pred (y :: ys) (List.cons_ne_nil y ys) d0 x]
    have hlen : (y :: ys).length = ys.length + 1 := rfl
    simp [hlen]

end OMA.P_oeis_a257313_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a257313_R1_H1_R1.H2 := by
  open OMA.S_oeis_a257313 OMA.P_oeis_a257313_R1_H1_R1_H2 in
  intro n hn p hp hgcd hunused
  let k := n - 2
  have hnk : n = k + 2 := by omega
  have hlen_k : (L k).length = k + 2 := L_length k
  have hne_k : L k ≠ [] := by intro h; simp [h] at hlen_k
  have hlast_eq : (L k).getLastD 1 = a n := by
    rw [getLastD_eq_getD_pred (L k) hne_k 0 1, hlen_k]
    unfold a
    rw [hnk]
    exact L_getD_prefix (show k ≤ k + 2 by omega) (by omega)
  have hnext_eq : a (n + 1) = next (L k) := by
    unfold a
    rw [hnk]
    rw [← L_getD_prefix (k := k + 1) (m := k + 3) (by omega) (by omega)]
    simp only [L, Nat.add_sub_cancel]
    have hlt : k + 2 < (L k ++ [next (L k)]).length := by simp [hlen_k]
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
    simp [hlen_k]
  have hnotmem : p + 8 ∉ L k := by
    intro hmem
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    have hjk : j < k + 2 := by omega
    have hgetD : (L k).getD j 0 = p + 8 := by
      rw [List.getD_eq_getElem _ _ hj]; exact hget
    have har : a (j + 1) = p + 8 := by
      unfold a
      simp only [Nat.add_sub_cancel]
      by_cases hle : j + 1 ≤ k
      · rw [L_getD_prefix hle (by omega), hgetD]
      · rw [← L_getD_prefix (k := k) (m := j + 1) (by omega) hjk, hgetD]
    exact hunused (j + 1) (by omega) har
  rw [hnext_eq]
  unfold next
  apply Nat.sInf_le
  refine ⟨⟨p, hp, rfl⟩, hnotmem, ?_⟩
  rw [hlast_eq]
  exact hgcd
