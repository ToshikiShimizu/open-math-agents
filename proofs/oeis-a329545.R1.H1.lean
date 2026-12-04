import OMAReductions.R_oeis_a329545_R1

-- Step oeis-a329545.R1.H1: hypothesis H1 of reduction oeis-a329545.R1
-- Credit: @ToshikiShimizu
-- H1 := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

namespace OMA.P_oeis_a329545_R1_H1

open OMA.S_oeis_a329545
open OMA.R_oeis_a329545_R1

private def isPalSmall (n : ℕ) : Bool :=
  if n < 10 then true
  else if n < 100 then n / 10 == n % 10
  else if n < 1000 then n / 100 == n % 10
  else n / 1000 == n % 10 && (n / 100) % 10 == (n / 10) % 10

private theorem digits10_lt_10 {n : ℕ} (h0 : 0 < n) (h1 : n < 10) :
    Nat.digits 10 n = [n] :=
  Nat.digits_of_lt 10 n (by omega) h1

private theorem digits10_step {n : ℕ} (h1 : 10 ≤ n) :
    Nat.digits 10 n = (n % 10) :: Nat.digits 10 (n / 10) := by
  have h := Nat.digits_add 10 (by norm_num) (n % 10) (n / 10) (Nat.mod_lt n (by norm_num))
    (Or.inr (by omega))
  have heq : n % 10 + 10 * (n / 10) = n := by omega
  rwa [heq] at h

private theorem isPalSmall_iff {n : ℕ} (hn : n < 10000) :
    isPalSmall n = true ↔ Pal n := by
  unfold isPalSmall Pal
  by_cases h1 : n < 10
  · simp only [h1, ↓reduceIte, true_iff]
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [digits10_lt_10 (by omega) h1]; simp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n < 100
    · simp only [h2, ↓reduceIte, beq_iff_eq]
      rw [digits10_step (by omega), digits10_lt_10 (by omega) (by omega)]
      simp [eq_comm]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : n < 1000
      · simp only [h3, ↓reduceIte, beq_iff_eq]
        rw [digits10_step (by omega), digits10_step (by omega),
            digits10_lt_10 (by omega) (by omega)]
        simp [Nat.div_div_eq_div_mul, eq_comm]
      · simp only [h3, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
        rw [digits10_step (by omega), digits10_step (by omega),
            digits10_step (by omega), digits10_lt_10 (by omega) (by omega)]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.cons.injEq, and_true, Nat.div_div_eq_div_mul]
        constructor <;> intro h <;> omega

private def okV (l : List ℕ) (t u : ℕ) : Bool :=
  if u == 0 then false
  else if u % 2 == 0 then
    isPalSmall (t + u) && !l.elem u
  else
    u ≤ t && isPalSmall (t - u) && !l.elem u

private theorem okV_iff {l : List ℕ} {t u : ℕ} (ht : total l = (t : ℤ))
    (hbound : t + u < 10000) :
    okV l t u = true ↔
      0 < u ∧ u ∉ l ∧ 0 ≤ total l + signed u ∧ Pal (total l + signed u).toNat := by
  unfold okV
  by_cases hu0 : u = 0
  · subst hu0; simp
  · simp only [beq_iff_eq, hu0, ↓reduceIte]
    by_cases hev : u % 2 = 0
    · simp only [hev, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, List.elem_iff]
      rw [isPalSmall_iff hbound]
      have hs : total l + signed u = ((t + u : ℕ) : ℤ) := by
        unfold signed; rw [if_pos hev, ht]; push_cast; ring
      rw [hs, Int.toNat_natCast]
      constructor
      · intro ⟨hp, hmem⟩
        exact ⟨by omega, hmem, by positivity, hp⟩
      · intro ⟨_, hmem, _, hp⟩
        exact ⟨hp, hmem⟩
    · simp only [hev, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, Bool.eq_false_iff, ne_eq, List.elem_iff]
      have hs : total l + signed u = (t : ℤ) - (u : ℤ) := by
        unfold signed; rw [if_neg hev, ht]; ring
      rw [hs]
      constructor
      · intro ⟨⟨hle, hp⟩, hmem⟩
        have hsub : ((t : ℤ) - (u : ℤ)).toNat = t - u := by omega
        rw [hsub]
        have hp' : Pal (t - u) := (isPalSmall_iff (by omega)).mp hp
        exact ⟨by omega, hmem, by omega, hp'⟩
      · intro ⟨_, hmem, hnonneg, hp⟩
        have hle : u ≤ t := by omega
        have hsub : ((t : ℤ) - (u : ℤ)).toNat = t - u := by omega
        rw [hsub] at hp
        exact ⟨⟨hle, (isPalSmall_iff (by omega)).mpr hp⟩, hmem⟩

private def stepOk (l : List ℕ) (t v : ℕ) : Bool :=
  t + v < 10000 && okV l t v && (List.range v).all (fun u => !okV l t u)

private theorem next_eq_of_stepOk {l : List ℕ} {t v : ℕ} (ht : total l = (t : ℤ))
    (h : stepOk l t v = true) : next l = v := by
  unfold stepOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hbound, hokv⟩, hall⟩ := h
  have hmem : v ∈ {u | 0 < u ∧ u ∉ l ∧ 0 ≤ total l + signed u ∧ Pal (total l + signed u).toNat} :=
    (okV_iff ht hbound).mp hokv
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨v, hmem⟩
    intro u hu
    by_contra hlt
    push Not at hlt
    have hfalse := hall u hlt
    have htrue := (okV_iff ht (by omega)).mpr hu
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue

private def checkSteps : List ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | l, t, v :: vs =>
    let t' := if v % 2 == 0 then t + v else t - v
    stepOk l t v && checkSteps (v :: l) t' vs

private theorem checkSteps_sound : ∀ (vs : List ℕ) (k t : ℕ),
    total (terms k) = (t : ℤ) →
    checkSteps (terms k) t vs = true →
    terms (k + vs.length) = vs.reverse ++ terms k
  | [], k, _, _, _ => by simp
  | v :: vs, k, t, ht, h => by
    unfold checkSteps at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hstep, hrest⟩ := h
    have hnext : next (terms k) = v := next_eq_of_stepOk ht hstep
    have hsucc : terms (k + 1) = v :: terms k := by
      rw [terms_succ, hnext]
    have hne : terms k ≠ [] := (inv k).2.2.1
    have hokv : okV (terms k) t v = true := by
      unfold stepOk at hstep
      simp only [Bool.and_eq_true] at hstep
      exact hstep.1.2
    have hbound : t + v < 10000 := by
      unfold stepOk at hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
      exact hstep.1.1
    have hspec := (okV_iff ht hbound).mp hokv
    have ht' : total (terms (k + 1)) = ((if v % 2 == 0 then t + v else t - v : ℕ) : ℤ) := by
      rw [hsucc, total_cons v hne, ht]
      by_cases hev : v % 2 = 0
      · simp only [beq_iff_eq, hev, ↓reduceIte]
        unfold signed; rw [if_pos hev]; push_cast; ring
      · simp only [beq_iff_eq, hev, ↓reduceIte]
        have hnonneg := hspec.2.2.1
        unfold signed at hnonneg ⊢
        rw [if_neg hev, ht] at hnonneg
        rw [if_neg hev]
        have hle : v ≤ t := by omega
        push_cast [hle]
        ring
    have hrest' : checkSteps (terms (k + 1)) (if v % 2 == 0 then t + v else t - v) vs = true := by
      rwa [hsucc]
    have ih := checkSteps_sound vs (k + 1) _ ht' hrest'
    have hlen : k + (v :: vs).length = (k + 1) + vs.length := by simp; omega
    rw [hlen, ih, hsucc]
    simp [List.reverse_cons, List.append_assoc]

private def prefixVals : List ℕ := [
  2, 3, 4, 18, 11, 5, 16, 13, 7, 6, 14, 15, 26, 22, 33,
  17, 28, 25, 36, 35, 9, 8, 58, 55, 44, 46, 10, 20, 30, 73,
  77, 66, 24, 40, 50, 103, 79, 68, 34, 23, 81, 48, 47, 80, 83,
  72, 54, 43, 85, 52, 49, 38, 37, 70, 64, 53, 87, 32, 27, 60,
  57, 90, 12, 45, 59, 92, 42, 75, 61, 94, 62, 95, 63, 74, 69,
  194, 21, 93, 114, 31, 105, 65, 76, 71, 82, 124, 41, 127, 39, 96,
  97, 84, 134, 51, 132, 91, 101, 67, 158, 125, 104, 115, 136, 147, 56,
  89, 19, 98, 99, 86, 144, 111, 113, 204, 135, 226, 202, 212, 192, 213,
  112, 223, 121, 131, 172, 222, 182, 233, 141, 232, 142, 243, 151, 242, 152,
  253, 162, 263, 273, 122, 252, 283, 161, 157, 106, 117, 168, 179, 29, 198,
  169, 78, 107, 208, 201, 88, 214, 225, 154, 143, 224, 235, 164, 153, 234,
  245, 174, 163, 244, 255, 184, 171, 262, 275, 316, 272, 293, 181, 191, 100
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem prefix_ok : checkSteps [1] 1 prefixVals = true := by
  decide

private theorem all_present :
    (List.range 100).all (fun i => (prefixVals.reverse ++ [1]).elem (i + 1)) = true := by
  decide

private theorem exists_a_of_mem_terms (k m : ℕ) (hm : m ∈ terms k) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  induction k with
  | zero =>
    simp [terms] at hm
    exact ⟨1, le_rfl, by simp [a, terms, hm]⟩
  | succ k ih =>
    rw [terms_succ, List.mem_cons] at hm
    rcases hm with rfl | hmem
    · exact ⟨k + 2, by omega, by simp [a, terms_succ]⟩
    · exact ih hmem

end OMA.P_oeis_a329545_R1_H1

theorem OMA.solution : OMA.R_oeis_a329545_R1.H1 := by
  intro m hm1 hm100
  have hterms : OMA.S_oeis_a329545.terms OMA.P_oeis_a329545_R1_H1.prefixVals.length =
      OMA.P_oeis_a329545_R1_H1.prefixVals.reverse ++ [1] := by
    have h0 : OMA.S_oeis_a329545.total (OMA.S_oeis_a329545.terms 0) = (1 : ℤ) := by
      simp [OMA.S_oeis_a329545.terms, OMA.S_oeis_a329545.total]
    have h := OMA.P_oeis_a329545_R1_H1.checkSteps_sound
      OMA.P_oeis_a329545_R1_H1.prefixVals 0 1 h0 OMA.P_oeis_a329545_R1_H1.prefix_ok
    simpa [OMA.S_oeis_a329545.terms] using h
  have hmem : m ∈ OMA.S_oeis_a329545.terms OMA.P_oeis_a329545_R1_H1.prefixVals.length := by
    rw [hterms]
    have hall := OMA.P_oeis_a329545_R1_H1.all_present
    rw [List.all_eq_true] at hall
    have hi := hall (m - 1) (List.mem_range.mpr (by omega))
    have hm' : m - 1 + 1 = m := by omega
    rw [hm', List.elem_iff] at hi
    exact hi
  exact OMA.P_oeis_a329545_R1_H1.exists_a_of_mem_terms _ m hmem
