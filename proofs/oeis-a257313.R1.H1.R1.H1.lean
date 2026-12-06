import OMAReductions.R_oeis_a257313_R1_H1_R1

-- Step oeis-a257313.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a257313.R1.H1.R1
-- Credit: @ToshikiShimizu
-- H1 := (∀ n ≥ 1, ∃ p : ℕ, p.Prime ∧ a n = p + 8) ∧ Set.InjOn a (Set.Ici 1)

namespace OMA.P_oeis_a257313_R1_H1_R1_H1

open OMA.S_oeis_a257313

private lemma exists_odd_prime_dvd_prime_add_eight {q : ℕ} (hq : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ q + 8 := by
  obtain ⟨k, m, hm_odd, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : q + 8 ≠ 0)
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    subst hm1
    rw [mul_one] at hkm
    have hq2 : 2 ≤ q := hq.two_le
    by_cases hk : k ≤ 3
    · have hpow : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk
      omega
    · have hk4 : 4 ≤ k := by omega
      have h8dvd : 8 ∣ 2 ^ k := by
        refine ⟨2 ^ (k - 3), ?_⟩
        rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, Nat.add_sub_of_le (by omega)]
      rw [← hkm] at h8dvd
      have h8q : 8 ∣ q := (Nat.dvd_add_left (dvd_refl 8)).mp h8dvd
      rcases hq.eq_one_or_self_of_dvd 8 h8q with h | h
      · omega
      · rw [← h] at hq; exact absurd hq (by decide)
  refine ⟨m.minFac, Nat.minFac_prime hm_ne_one, ?_, ?_⟩
  · intro hr2
    have h2m : 2 ∣ m := hr2 ▸ Nat.minFac_dvd m
    obtain ⟨t, ht⟩ := hm_odd
    obtain ⟨s, hs⟩ := h2m
    omega
  · exact dvd_trans (Nat.minFac_dvd m) ⟨2 ^ k, by linarith⟩

private lemma le_foldr_max (l : List ℕ) : ∀ y ∈ l, y ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih y hmem) (le_max_right _ _)

private lemma next_set_nonempty (l : List ℕ)
    (hlast : ∃ q : ℕ, q.Prime ∧ l.getLastD 1 = q + 8) :
    {m : ℕ | (∃ p : ℕ, p.Prime ∧ m = p + 8) ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 1)}.Nonempty := by
  obtain ⟨q, hq, hxq⟩ := hlast
  obtain ⟨r, hr, hr2, hrdvd⟩ := exists_odd_prime_dvd_prime_add_eight hq
  rw [← hxq] at hrdvd
  have : Fact r.Prime := ⟨hr⟩
  have h8ne : (-8 : ZMod r) ≠ 0 := by
    intro h0
    have h80 : ((8 : ℕ) : ZMod r) = 0 := by
      have := congrArg Neg.neg h0
      simpa using this
    have hr8 : r ∣ 8 := (ZMod.natCast_eq_zero_iff 8 r).mp h80
    have hr2dvd : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 3 from hr8)
    rcases Nat.prime_two.eq_one_or_self_of_dvd r hr2dvd with h | h
    · exact hr.ne_one h
    · exact hr2 h
  have hu : IsUnit (-8 : ZMod r) := isUnit_iff_ne_zero.mpr h8ne
  let B := l.foldr max 0
  obtain ⟨p, hpB, hp, hpm⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := r) hu B
  refine ⟨p + 8, ⟨p, hp, rfl⟩, ?_, ?_⟩
  · intro hmem
    have hle := le_foldr_max l (p + 8) hmem
    omega
  · have hrp8 : r ∣ p + 8 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hpm]
      ring
    have hrgcd : r ∣ Nat.gcd (p + 8) (l.getLastD 1) := Nat.dvd_gcd hrp8 hrdvd
    have hgcd_pos : 0 < Nat.gcd (p + 8) (l.getLastD 1) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    have hle : r ≤ Nat.gcd (p + 8) (l.getLastD 1) := Nat.le_of_dvd hgcd_pos hrgcd
    have hr1 : 1 < r := hr.one_lt
    omega

private lemma getLastD_mem {l : List ℕ} (hl : l ≠ []) (d : ℕ) : l.getLastD d ∈ l := by
  induction l generalizing d with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      change (y :: ys).getLastD x ∈ x :: y :: ys
      exact List.mem_cons_of_mem x (ih (List.cons_ne_nil y ys) x)

private lemma L_props (k : ℕ) :
    (L k).length = k + 2 ∧ (L k).Nodup ∧ ∀ x ∈ L k, ∃ p : ℕ, p.Prime ∧ x = p + 8 := by
  induction k with
  | zero =>
    refine ⟨rfl, by decide, ?_⟩
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨2, Nat.prime_two, rfl⟩
    · exact ⟨3, Nat.prime_three, rfl⟩
  | succ k ih =>
    obtain ⟨hlen, hnodup, hall⟩ := ih
    have hne : L k ≠ [] := by intro h; simp [h] at hlen
    have hlast : ∃ q : ℕ, q.Prime ∧ (L k).getLastD 1 = q + 8 :=
      hall _ (getLastD_mem hne 1)
    have hmem := Nat.sInf_mem (next_set_nonempty (L k) hlast)
    change (∃ p : ℕ, p.Prime ∧ next (L k) = p + 8) ∧ next (L k) ∉ L k ∧
      1 < Nat.gcd (next (L k)) ((L k).getLastD 1) at hmem
    obtain ⟨hform, hnotmem, _⟩ := hmem
    refine ⟨?_, ?_, ?_⟩
    · simp [L, hlen]
    · simp only [L, List.nodup_append, hnodup, List.nodup_singleton, List.mem_singleton,
        true_and]
      intro a ha b hb heq
      subst heq
      subst hb
      exact hnotmem ha
    · intro x hx
      simp only [L, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hall x hx
      · exact hform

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
      have hlen : (L m).length = m + 2 := (L_props m).1
      have him : i < (L m).length := by omega
      rw [List.getD_eq_getElem _ _ him,
        List.getD_eq_getElem _ _ (by simp [hlen]; omega),
        List.getElem_append_left him]

end OMA.P_oeis_a257313_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a257313_R1_H1_R1.H1 := by
  open OMA.S_oeis_a257313 OMA.P_oeis_a257313_R1_H1_R1_H1 in
  constructor
  · intro n hn
    unfold a
    have hlen : (L n).length = n + 2 := (L_props n).1
    have hi : n - 1 < (L n).length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact (L_props n).2.2 _ (List.getElem_mem hi)
  · intro i hi j hj heq
    have hi1 : 1 ≤ i := hi
    have hj1 : 1 ≤ j := hj
    let m := max i j
    have him : i ≤ m := le_max_left i j
    have hjm : j ≤ m := le_max_right i j
    have h1 : a i = (L m).getD (i - 1) 0 := L_getD_prefix him (by omega)
    have h2 : a j = (L m).getD (j - 1) 0 := L_getD_prefix hjm (by omega)
    rw [h1, h2] at heq
    have hlen : (L m).length = m + 2 := (L_props m).1
    have hlti : i - 1 < (L m).length := by omega
    have hltj : j - 1 < (L m).length := by omega
    rw [List.getD_eq_getElem _ _ hlti, List.getD_eq_getElem _ _ hltj] at heq
    have hnodup : (L m).Nodup := (L_props m).2.1
    have hidx : i - 1 = j - 1 := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
