import OMAReductions.R_oeis_a237706_R1

open OMA.S_oeis_a237706

private def offsets : List ℕ :=
  [1, 2, 7, 8, 9, 10, 23, 24, 25, 26, 27, 28, 53, 54, 55, 56, 57, 58,
    97, 98, 99, 100, 151, 152, 153, 154, 155, 156, 227, 228, 311, 312,
    419, 420, 541, 542, 543, 544, 545, 546, 661, 662, 663, 664, 665, 666,
    667, 668, 669, 670, 671, 672, 827, 828, 1009, 1010, 1011, 1012]

private def exceptionList : List ℕ := [3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149]

private theorem exceptionList_eq : exceptionList.toFinset =
    ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ) := by decide +kernel

-- Bit k is set exactly when k is a prime in the checked range.
private def primeBits : ℕ := 615115963954015209624249655058701755054409009644069724097928745935511433694483754841473430857928790629622607076360612365554068718037597375227404914608928200800207582329395774490827329265491753202202193985069832100280894282829895610905532032985447386929681110051127099309117984052318257446290512137320421341651375993919743529393940332703544978295842796604681157612830617816147441563180370599453891242446531666776542384697979279248918917153507610164300805095450234117991931855274987439668423638977294634463539618876877188304288668656469780644256162349589129621426182918689571037910429842717895996425368051996418302035214156761003425019969436865083388532952592498928426806378768225671525760470839622146056740661625695097690610502171131144421839426711904585778798337729449528726194728203117818395871346533433471556181319639944879527718432404275941351464919022279495359775473056761118535897057482334702020780

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem prime_bit (k : ℕ) (hk : k ≤ 3000) :
    primeBits.testBit k = true ↔ k.Prime := by
  have check (b : ℕ) (hb : b ≤ 30) : ∀ i : Fin 100,
      let t := 100 * b + i.val
      t ≤ 3000 → (primeBits.testBit t = true ↔ t.Prime) := by
    simp only [Nat.prime_def_minFac]
    interval_cases b <;> decide +kernel
  have h := check (k / 100) (by omega) ⟨k % 100, by omega⟩
  dsimp at h
  rw [show 100 * (k / 100) + k % 100 = k by omega] at h
  exact h hk

private def countBits : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBits n + if primeBits.testBit n then 1 else 0

private theorem countBits_eq (n : ℕ) (h : n ≤ 3001) :
    countBits n = Nat.count Nat.Prime n := by
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
    rw [countBits, Nat.count_succ, ih (by omega)]
    simp only [prime_bit n (by omega)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem square_count (d : ℕ) (hd : d ∈ offsets) : IsSquare d.primeCounting := by
  have bound : offsets.all (fun x => decide (x ≤ 3000)) = true := by decide +kernel
  have hdle := of_decide_eq_true (List.all_eq_true.mp bound d hd)
  have certify : offsets.all (fun x =>
      let c := countBits (x + 1)
      decide (c.sqrt * c.sqrt = c)) = true := by
    decide +kernel
  have hc := of_decide_eq_true (List.all_eq_true.mp certify d hd)
  have hcount : countBits (d + 1) = d.primeCounting := countBits_eq _ (by omega)
  rw [hcount] at hc
  exact ⟨d.primeCounting.sqrt, hc.symm⟩

-- The two masks record positions covered by at least one or at least two offsets.
private def cover : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | d :: ds =>
    let masks := cover ds
    let shifted := primeBits <<< d
    (shifted ||| masks.1, masks.2 ||| (shifted &&& masks.1))

private def covers (n d : ℕ) : Prop := d ≤ n ∧ primeBits.testBit (n - d) = true

private theorem shifted_sound {n d : ℕ} (h : (primeBits <<< d).testBit n = true) :
    covers n d := by
  rw [Nat.testBit_shiftLeft] at h
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

private theorem one_sound {n : ℕ} {ds : List ℕ} (h : (cover ds).1.testBit n = true) :
    ∃ d ∈ ds, covers n d := by
  induction ds with
  | nil => simp [cover] at h
  | cons d ds ih =>
    change ((primeBits <<< d) ||| (cover ds).1).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨d, List.mem_cons_self, shifted_sound h⟩
    · obtain ⟨e, he, hc⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem d he, hc⟩

private theorem two_sound {n : ℕ} {ds : List ℕ} (hn : ds.Nodup)
    (h : (cover ds).2.testBit n = true) :
    ∃ d ∈ ds, ∃ e ∈ ds, covers n d ∧ covers n e ∧ d ≠ e := by
  induction ds with
  | nil => simp [cover] at h
  | cons d ds ih =>
    have hn' := List.nodup_cons.mp hn
    change ((cover ds).2 ||| ((primeBits <<< d) &&& (cover ds).1)).testBit n = true at h
    rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at h
    rcases h with h | ⟨hd, he⟩
    · obtain ⟨e, he, f, hf, hc, hc', hne⟩ := ih hn'.2 h
      exact ⟨e, List.mem_cons_of_mem d he, f, List.mem_cons_of_mem d hf, hc, hc', hne⟩
    · obtain ⟨e, he, hc⟩ := one_sound he
      exact ⟨d, List.mem_cons_self, e, List.mem_cons_of_mem d he,
        shifted_sound hd, hc, fun eq => hn'.1 (eq.symm ▸ he)⟩

private def maskOf : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2 ^ d ||| maskOf ds

private theorem maskOf_test (ds : List ℕ) (n : ℕ) :
    (maskOf ds).testBit n = true ↔ n ∈ ds := by
  induction ds with
  | nil => simp [maskOf]
  | cons d ds ih =>
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def intervalMask : ℕ := (2 ^ 2998 - 1) <<< 3

private theorem interval_bit {n : ℕ} (h₁ : 2 < n) (h₂ : n ≤ 3000) :
    intervalMask.testBit n = true := by
  simp only [intervalMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    show 3 ≤ n by omega, show n - 3 < 2998 by omega, decide_true, Bool.and_self]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem cover_certificate :
    (cover offsets).1 &&& intervalMask = intervalMask ∧
    ((cover offsets).2 ||| maskOf exceptionList) &&& intervalMask = intervalMask := by
  decide +kernel

private theorem coverage_one {n : ℕ} (h₁ : 2 < n) (h₂ : n ≤ 3000) :
    (cover offsets).1.testBit n = true := by
  have h := congrArg (fun m : ℕ => m.testBit n) cover_certificate.1
  simpa [Nat.testBit_and, interval_bit h₁ h₂] using h

private theorem coverage_two {n : ℕ} (h₁ : 2 < n) (h₂ : n ≤ 3000) (he : n ∉ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ)) :
    (cover offsets).2.testBit n = true := by
  have h := congrArg (fun m : ℕ => m.testBit n) cover_certificate.2
  have hf : (maskOf exceptionList).testBit n = false := by
    apply Bool.eq_false_iff.mpr
    intro hbit
    apply he
    rw [← exceptionList_eq]
    exact List.mem_toFinset.mpr ((maskOf_test _ _).mp hbit)
  simpa [Nat.testBit_and, Nat.testBit_or, interval_bit h₁ h₂, hf] using h

private theorem witness_mem {n d : ℕ} (hn : n ≤ 3000) (hd : d ∈ offsets)
    (hc : covers n d) : P n (n - d) := by
  have hpos : 0 < d := by
    have hall : offsets.all (fun t => decide (0 < t)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall d hd)
  have hp := (prime_bit (n - d) (by omega)).mp hc.2
  have hle := hc.1
  refine ⟨hp, by omega, ?_⟩
  rw [show n - (n - d) = d by have := hc.1; omega]
  exact square_count d hd

theorem OMA.solution : OMA.R_oeis_a237706_R1.H1 := by
  intro n hn hbound
  have finite : {p : ℕ | P n p}.Finite :=
    (Set.finite_lt_nat n).subset fun _ h => h.2.1
  constructor
  · intro hlarge
    obtain ⟨d, hd, hc⟩ := one_sound (coverage_one hlarge hbound)
    exact (Set.ncard_pos finite).mpr ⟨n - d, witness_mem hbound hd hc⟩
  · intro hcount
    have hlarge : 2 < n := by
      by_contra! hsmall
      obtain ⟨p, hp⟩ := (Set.ncard_pos finite).mp (show 0 < a n by omega)
      have hp2 := (show P n p from hp).1.two_le
      have hpn := (show P n p from hp).2.1
      omega
    by_contra hnot
    obtain ⟨d, hd, e, he, hdc, hec, hne⟩ :=
      two_sound (show offsets.Nodup by decide +kernel) (coverage_two hlarge hbound hnot)
    have heq := (Set.ncard_le_one finite).mp (show {p : ℕ | P n p}.ncard ≤ 1 by
      change a n ≤ 1
      omega) (n - d) (witness_mem hbound hd hdc) (n - e) (witness_mem hbound he hec)
    have hdle := hdc.1
    have hele := hec.1
    omega
