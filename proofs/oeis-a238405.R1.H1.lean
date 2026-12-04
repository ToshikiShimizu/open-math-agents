import OMAReductions.R_oeis_a238405_R1

-- Step oeis-a238405.R1.H1: hypothesis H1 of reduction oeis-a238405.R1
-- Credit: @ToshikiShimizu
-- H1 := ∀ n : ℕ, n ≤ 1000 → (6 < n → 0 < a n) ∧ (a n = 1 ↔ n ∈ ({5, 7, 13, 16, 18, 24, 29, 71, 72, 158} : Finset ℕ))

namespace OMA.P_oeis_a238405_R1_H1

open OMA.S_oeis_a238405
open OMA.R_oeis_a238405_R1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => n ≤ p || n % p != 0)

private theorem mem_smallPrimes_of_prime_le48 {p : ℕ} (hp : p.Prime) (hle : p ≤ 48) :
    p ∈ smallPrimes := by
  have hdec : (List.range 49).all (fun x => !decide x.Prime || smallPrimes.elem x) = true := by
    decide
  rw [List.all_eq_true] at hdec
  have hx := hdec p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.elem_iff] at hx
  rcases hx with hnp | hmem
  · exact absurd hp hnp
  · exact hmem

private theorem two_le_of_mem_smallPrimes {p : ℕ} (hp : p ∈ smallPrimes) : 2 ≤ p := by
  have hdec : smallPrimes.all (fun x => 2 ≤ x) = true := by decide
  rw [List.all_eq_true] at hdec
  simpa using hdec p hp

private theorem isPrimeB_iff {n : ℕ} (hn : n ≤ 2400) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hmf_le48 : n.minFac ≤ 48 := by nlinarith
    have hmf_lt : n.minFac < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hne : n.minFac ≠ n := fun h => hnp (h ▸ hmf_prime)
      omega
    have hmem := mem_smallPrimes_of_prime_le48 hmf_prime hmf_le48
    rcases hall n.minFac hmem with hle | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    refine ⟨hp.two_le, fun p hmem => ?_⟩
    by_cases hle : n ≤ p
    · exact Or.inl hle
    · right
      have hp2 : 2 ≤ p := two_le_of_mem_smallPrimes hmem
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega

private def buildPiAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, i, c =>
    let c' := if isPrimeB i then c + 1 else c
    c' :: buildPiAux n (i + 1) c'

private theorem buildPiAux_getD :
    ∀ (n i c j : ℕ), j < n → i + j ≤ 2400 → c = Nat.count Nat.Prime i →
    (buildPiAux n i c).getD j 0 = Nat.count Nat.Prime (i + j + 1)
  | 0, _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, i, c, 0, _, hle, hc => by
    unfold buildPiAux
    simp only [List.getD_cons_zero]
    rw [hc, Nat.add_zero, Nat.count_succ]
    have hiff : isPrimeB i = true ↔ i.Prime := isPrimeB_iff (by omega)
    by_cases hp : i.Prime
    · simp [hiff.mpr hp, hp]
    · have hf : isPrimeB i = false := Bool.eq_false_iff.mpr (fun h => hp (hiff.mp h))
      simp [hf, hp]
  | n + 1, i, c, j + 1, hj, hle, hc => by
    unfold buildPiAux
    simp only [List.getD_cons_succ]
    have hc' : (if isPrimeB i = true then c + 1 else c) = Nat.count Nat.Prime (i + 1) := by
      rw [hc, Nat.count_succ]
      have hiff : isPrimeB i = true ↔ i.Prime := isPrimeB_iff (by omega)
      by_cases hp : i.Prime
      · simp [hiff.mpr hp, hp]
      · have hf : isPrimeB i = false := Bool.eq_false_iff.mpr (fun h => hp (hiff.mp h))
        simp [hf, hp]
    have ih := buildPiAux_getD n (i + 1) _ j (by omega) (by omega) hc'
    have hidx : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
    rwa [hidx] at ih

private def piList : List ℕ := buildPiAux 1001 0 0

private theorem piList_getD {m : ℕ} (hm : m ≤ 1000) :
    piList.getD m 0 = Nat.primeCounting m := by
  unfold piList Nat.primeCounting Nat.primeCounting'
  have h := buildPiAux_getD 1001 0 0 m (by omega) (by omega) (by simp)
  simpa using h

private def primesList : List ℕ := (List.range 2334).filter isPrimeB

set_option maxRecDepth 8192 in
private theorem primesList_length : primesList.length = 345 := by decide

private theorem list_filter_range_lt {N p : ℕ} (hp : p ≤ N) (f : ℕ → Bool) :
    ((List.range N).filter f).filter (fun x => decide (x < p)) = (List.range p).filter f := by
  have hsplit : List.range N = List.range p ++ (List.range (N - p)).map (p + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hp]
  rw [hsplit, List.filter_append, List.filter_append]
  have hleft : ((List.range p).filter f).filter (fun x => decide (x < p)) = (List.range p).filter f := by
    apply List.filter_eq_self.mpr
    intro x hx
    rw [List.mem_filter, List.mem_range] at hx
    simp [hx.1]
  have hright : (((List.range (N - p)).map (p + ·)).filter f).filter (fun x => decide (x < p)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [List.mem_filter, List.mem_map] at hx
    obtain ⟨⟨y, _, rfl⟩, _⟩ := hx
    simp
  rw [hleft, hright, List.append_nil]

private theorem list_filter_lt_of_pairwise :
    ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l.Pairwise (· < ·) →
    l.filter (fun x => decide (x < l[i])) = l.take i
  | [], i, hi, _ => absurd hi (by simp)
  | a :: t, 0, _, hpw => by
    simp only [List.getElem_cons_zero, List.take_zero]
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · simp
    · have hlt := (List.pairwise_cons.mp hpw).1 x hxt
      simp [Nat.not_lt.mpr (le_of_lt hlt)]
  | a :: t, i + 1, hi, hpw => by
    obtain ⟨ha, htpw⟩ := List.pairwise_cons.mp hpw
    have hmem : t[i]'(by simpa using hi) ∈ t := List.getElem_mem _
    have halt : a < t[i]'(by simpa using hi) := ha _ hmem
    simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true halt, ↓reduceIte,
      List.take_succ_cons]
    congr 1
    exact list_filter_lt_of_pairwise t i (by simpa using hi) htpw

set_option maxRecDepth 8192 in
private theorem primesList_getD {i : ℕ} (hi : i < 345) :
    primesList.getD i 0 = Nat.nth Nat.Prime i := by
  have hi' : i < primesList.length := by rw [primesList_length]; exact hi
  rw [List.getD_eq_getElem _ _ hi']
  set p := primesList[i]'hi' with hp_def
  have hpmem : p ∈ primesList := List.getElem_mem hi'
  have hp_lt : p < 2334 := by
    unfold primesList at hpmem
    rw [List.mem_filter, List.mem_range] at hpmem
    exact hpmem.1
  have hp_prime : p.Prime := by
    unfold primesList at hpmem
    rw [List.mem_filter] at hpmem
    exact (isPrimeB_iff (by omega)).mp hpmem.2
  have hpw : primesList.Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have htake := list_filter_lt_of_pairwise primesList i hi' hpw
  have hrange := list_filter_range_lt (le_of_lt hp_lt) isPrimeB
  have heq_filter : (List.range p).filter isPrimeB = (List.range p).filter (fun x => decide x.Prime) := by
    apply List.filter_congr
    intro x hx
    rw [List.mem_range] at hx
    have hiff := isPrimeB_iff (n := x) (by omega)
    by_cases hxp : x.Prime
    · simp [hiff.mpr hxp, hxp]
    · have hf : isPrimeB x = false := Bool.eq_false_iff.mpr (fun h => hxp (hiff.mp h))
      simp [hf, hxp]
  have hcount : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range]
    have hcard : ((Finset.range p).filter Nat.Prime).card = ((List.range p).filter (fun x => decide x.Prime)).length := by
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      congr 1
      ext x
      simp
    rw [hcard, ← heq_filter, ← hrange]
    change (primesList.filter (fun x => decide (x < p))).length = i
    rw [htake, List.length_take, Nat.min_eq_left (le_of_lt hi')]
  rw [← hcount, Nat.nth_count hp_prime]

private inductive BTree
  | leaf (v : ℕ)
  | node (l r : BTree)

private def BTree.get : BTree → ℕ → ℕ → ℕ
  | .leaf v, _, _ => v
  | .node l _, 0, _ => l.get 0 0
  | .node l r, d + 1, i =>
    if i % 2 == 0 then l.get d (i / 2) else r.get d (i / 2)

private def uninterleave : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := uninterleave rest
    (a :: p.1, b :: p.2)

private theorem uninterleave_fst_getD :
    ∀ (l : List ℕ) (j : ℕ), (uninterleave l).1.getD j 0 = l.getD (2 * j) 0
  | [], j => by simp [uninterleave]
  | [a], 0 => by simp [uninterleave]
  | [a], j + 1 => by
    simp only [uninterleave, List.getD_cons_succ, List.getD_nil]
    have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [this, List.getD_cons_succ, List.getD_nil]
  | a :: b :: rest, 0 => by simp [uninterleave]
  | a :: b :: rest, j + 1 => by
    simp only [uninterleave, List.getD_cons_succ]
    have : 2 * (j + 1) = (2 * j) + 2 := by omega
    rw [this]
    exact uninterleave_fst_getD rest j

private theorem uninterleave_snd_getD :
    ∀ (l : List ℕ) (j : ℕ), (uninterleave l).2.getD j 0 = l.getD (2 * j + 1) 0
  | [], j => by simp [uninterleave]
  | [a], j => by simp [uninterleave]
  | a :: b :: rest, 0 => by simp [uninterleave]
  | a :: b :: rest, j + 1 => by
    simp only [uninterleave, List.getD_cons_succ]
    have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [this, List.getD_cons_succ]
    exact uninterleave_snd_getD rest j

private def BTree.ofList : ℕ → List ℕ → BTree
  | 0, l => .leaf (l.headD 0)
  | d + 1, l =>
    let p := uninterleave l
    .node (ofList d p.1) (ofList d p.2)

private theorem BTree.get_ofList :
    ∀ (d : ℕ) (l : List ℕ) (i : ℕ), i < 2 ^ d → (BTree.ofList d l).get d i = l.getD i 0
  | 0, l, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    cases l <;> simp [BTree.ofList, BTree.get]
  | d + 1, l, i, hi => by
    unfold BTree.ofList BTree.get
    have hhalf : i / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    by_cases hev : i % 2 = 0
    · simp only [beq_iff_eq, hev, ↓reduceIte]
      rw [BTree.get_ofList d _ _ hhalf, uninterleave_fst_getD]
      have : 2 * (i / 2) = i := by omega
      rw [this]
    · simp only [beq_iff_eq, hev, ↓reduceIte]
      rw [BTree.get_ofList d _ _ hhalf, uninterleave_snd_getD]
      have : 2 * (i / 2) + 1 = i := by omega
      rw [this]

private def piTree : BTree := BTree.ofList 10 piList
private def primeTree : BTree := BTree.ofList 9 primesList

private theorem piTree_get {m : ℕ} (hm : m ≤ 1000) :
    piTree.get 10 m = Nat.primeCounting m := by
  unfold piTree
  rw [BTree.get_ofList 10 piList m (by omega), piList_getD hm]

private theorem primeTree_get {k : ℕ} (hk1 : 1 ≤ k) (hk345 : k ≤ 345) :
    primeTree.get 9 (k - 1) = prime k := by
  unfold primeTree prime
  rw [BTree.get_ofList 9 primesList (k - 1) (by omega), primesList_getD (by omega)]

private def isTriSmall (x : ℕ) : Bool :=
  (List.range 50).any (fun t => t * (t + 1) / 2 == x)

private theorem isTriSmall_iff {x : ℕ} (hx : x < 1275) :
    isTriSmall x = true ↔ ∃ t : ℕ, x = t * (t + 1) / 2 := by
  unfold isTriSmall
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht.symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_, rfl⟩
    by_contra hge
    have h50 : 50 ≤ t := by omega
    have hmul : 50 * 51 ≤ t * (t + 1) := Nat.mul_le_mul h50 (by omega)
    omega

private def exactCount (n : ℕ) : ℕ :=
  ((List.range n).filter (fun k =>
    0 < k && isTriSmall (primeTree.get 9 (k - 1) + piTree.get 10 (n - k)))).length

set_option maxRecDepth 8192 in
private theorem exactCount_eq_a {n : ℕ} (hn : n ≤ 158) : exactCount n = a n := by
  unfold exactCount a
  have hle345 : ∀ k < n, k ≤ 345 := fun k hk => by omega
  have hsum_lt : ∀ k, 0 < k → k < n →
      primeTree.get 9 (k - 1) + piTree.get 10 (n - k) < 1275 := by
    intro k hk0 hkn
    have hpr : (List.range 158).all (fun j => primeTree.get 9 j < 1000) = true := by decide
    have hpi : (List.range 159).all (fun m => piTree.get 10 m < 275) = true := by decide
    rw [List.all_eq_true] at hpr hpi
    have h1 := of_decide_eq_true (hpr (k - 1) (List.mem_range.mpr (by omega)))
    have h2 := of_decide_eq_true (hpi (n - k) (List.mem_range.mpr (by omega)))
    omega
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_Ioo, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hkn, hk0, htri⟩
    refine ⟨⟨hk0, hkn⟩, ?_⟩
    rw [← primeTree_get (by omega) (by omega), ← piTree_get (by omega)]
    exact (isTriSmall_iff (hsum_lt k hk0 hkn)).mp htri
  · rintro ⟨⟨hk0, hkn⟩, htri⟩
    refine ⟨hkn, hk0, ?_⟩
    rw [← primeTree_get (by omega) (by omega), ← piTree_get (by omega)] at htri
    exact (isTriSmall_iff (hsum_lt k hk0 hkn)).mpr htri

private def zeroSet : List ℕ := [0, 1, 2, 4, 6]
private def oneSet : List ℕ := [5, 7, 13, 16, 18, 24, 29, 71, 72, 158]

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (0,0,0,0), (0,0,0,0), (0,0,0,0), (1,2,2,2), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0),
  (1,3,2,3), (1,3,4,4), (1,3,4,4), (1,3,8,6), (5,5,8,6), (0,0,0,0), (3,4,5,5), (3,4,5,5),
  (0,0,0,0), (7,6,14,9), (0,0,0,0), (2,4,16,10), (1,4,2,4), (1,4,9,7), (1,4,11,8), (1,4,4,5),
  (0,0,0,0), (4,5,6,6), (4,5,6,6), (6,6,10,8), (6,6,10,8), (0,0,0,0), (18,11,27,14), (8,7,12,9),
  (3,5,8,7), (3,5,8,7), (5,6,8,7), (5,6,8,7), (8,7,15,10), (15,10,20,12), (7,7,20,12), (2,5,7,7),
  (2,5,7,7), (2,5,7,7), (1,5,2,5), (1,5,7,7), (23,13,25,14), (23,13,25,14), (25,14,39,18), (4,6,25,14),
  (4,6,30,15), (4,6,39,18), (4,6,9,8), (9,8,14,10), (14,10,19,12), (6,7,14,10), (6,7,11,9), (6,7,11,9),
  (3,6,6,7), (3,6,6,7), (3,6,6,7), (3,6,13,10), (3,6,22,13), (3,6,22,13), (22,13,29,15), (2,6,10,9),
  (2,6,5,7), (2,6,5,7), (2,6,10,9), (2,6,8,8), (1,6,2,6), (1,6,28,15), (1,6,28,15), (0,0,0,0),
  (0,0,0,0), (12,10,41,19), (7,8,12,10), (7,8,12,10), (7,8,12,10), (4,7,7,8), (4,7,12,10), (4,7,24,14),
  (4,7,24,14), (4,7,24,14), (4,7,15,11), (15,11,21,13), (15,11,17,12), (15,11,17,12), (3,7,17,12), (3,7,17,12),
  (3,7,9,9), (3,7,6,8), (3,7,6,8), (3,7,6,8), (6,8,20,13), (6,8,26,15), (6,8,26,15), (26,15,52,22),
  (26,15,52,22), (14,11,52,22), (14,11,52,22), (2,7,14,11), (2,7,11,10), (2,7,11,10), (1,7,2,7), (1,7,5,8),
  (5,8,11,10), (5,8,11,10), (11,10,73,27), (11,10,36,18), (19,13,25,15), (8,9,19,13), (8,9,13,11), (10,10,13,11),
  (10,10,13,11), (4,8,13,11), (4,8,7,9), (4,8,7,9), (4,8,16,12), (30,16,35,18), (30,16,47,21), (47,21,93,31),
  (61,24,93,31), (12,11,61,24), (12,11,39,19), (12,11,22,14), (12,11,22,14), (39,19,55,23), (39,19,63,25), (39,19,60,24),
  (60,24,63,25), (60,24,63,25), (3,8,60,24), (3,8,18,13), (3,8,18,13), (3,8,18,13), (18,13,29,16), (18,13,29,16),
  (18,13,77,28), (6,9,18,13), (6,9,18,13), (2,8,6,9), (1,8,2,8), (1,8,6,9), (1,8,6,9), (1,8,9,10),
  (1,8,5,9), (1,8,5,9), (1,8,5,9), (1,8,5,9), (1,8,5,9), (1,8,5,9), (5,9,17,13), (5,9,17,13),
  (5,9,17,13), (5,9,17,13), (21,14,24,15), (21,14,113,35), (21,14,148,41), (21,14,148,41), (0,0,0,0), (8,10,20,14),
  (8,10,11,11), (8,10,11,11), (8,10,20,14), (8,10,14,12), (8,10,14,12), (20,14,27,16), (20,14,34,18), (4,9,10,11),
  (4,9,10,11), (4,9,10,11), (4,9,7,10), (7,10,10,11), (7,10,10,11), (7,10,13,12), (13,12,33,18), (13,12,26,16),
  (3,9,26,16), (3,9,33,18), (3,9,33,18), (3,9,16,13), (3,9,16,13), (3,9,16,13), (16,13,19,14), (2,9,19,14),
  (2,9,19,14), (2,9,19,14), (2,9,45,21), (2,9,6,10), (2,9,6,10), (2,9,6,10), (2,9,6,10), (2,9,6,10),
  (1,9,2,9), (1,9,6,10), (6,10,25,16), (6,10,25,16), (6,10,25,16), (25,16,40,20), (5,10,40,20), (5,10,40,20),
  (5,10,9,11), (5,10,9,11), (22,15,40,20), (30,17,36,19), (30,17,36,19), (30,17,32,18), (30,17,32,18), (30,17,32,18),
  (15,13,30,17), (15,13,32,18), (15,13,32,18), (15,13,18,14), (18,14,52,23), (18,14,52,23), (18,14,35,19), (35,19,56,24),
  (17,14,43,21), (17,14,43,21), (17,14,43,21), (8,11,17,14), (8,11,17,14), (8,11,17,14), (8,11,11,12), (8,11,11,12),
  (8,11,11,12), (8,11,11,12), (8,11,11,12), (4,10,8,11), (4,10,8,11), (4,10,8,11), (4,10,8,11), (11,12,28,17),
  (3,10,11,12), (3,10,11,12), (3,10,7,11), (3,10,7,11), (21,15,24,16), (10,12,14,13), (10,12,14,13), (14,13,21,15),
  (14,13,21,15), (2,10,21,15), (1,10,2,10), (1,10,13,13), (1,10,13,13), (1,10,13,13), (1,10,24,16), (1,10,6,11),
  (1,10,6,11), (1,10,6,11), (1,10,6,11), (1,10,6,11), (6,11,38,20), (6,11,38,20), (6,11,38,20), (6,11,16,14),
  (6,11,16,14), (27,17,38,20), (27,17,38,20), (27,17,38,20), (19,15,38,20), (19,15,50,23), (5,11,19,15), (5,11,12,13),
  (5,11,12,13), (5,11,12,13), (5,11,9,12), (5,11,9,12), (9,12,12,13), (9,12,19,15), (9,12,23,16), (9,12,23,16),
  (23,16,34,19), (23,16,42,21), (33,19,42,21), (33,19,82,30), (33,19,49,23), (33,19,49,23), (33,19,37,20), (33,19,37,20),
  (33,19,37,20), (4,11,33,19), (4,11,33,19), (4,11,33,19), (4,11,37,20), (8,12,37,20), (3,11,8,12), (3,11,8,12),
  (3,11,8,12), (3,11,15,14), (3,11,7,12), (3,11,7,12), (3,11,7,12), (3,11,7,12), (3,11,7,12), (3,11,7,12),
  (7,12,18,15), (7,12,18,15), (7,12,18,15), (7,12,46,22), (17,15,46,22), (17,15,30,18), (17,15,30,18), (10,13,17,15),
  (10,13,17,15), (10,13,17,15), (10,13,17,15), (10,13,14,14), (10,13,14,14), (2,11,10,13), (2,11,10,13), (2,11,10,13),
  (1,11,2,11), (1,11,10,13), (10,13,14,14), (10,13,14,14), (10,13,14,14), (14,14,71,28), (14,14,35,20), (6,12,14,14),
  (6,12,14,14), (6,12,35,20), (6,12,29,18), (29,18,35,20), (13,14,29,18), (13,14,29,18), (29,18,35,20), (29,18,35,20),
  (21,16,29,18), (21,16,29,18), (21,16,29,18), (21,16,29,18), (29,18,53,24), (20,16,29,18), (20,16,29,18), (20,16,24,17),
  (5,12,20,16), (5,12,43,22), (5,12,31,19), (5,12,28,18), (5,12,28,18), (5,12,31,19), (43,22,52,24), (43,22,52,24),
  (43,22,52,24), (43,22,80,30), (9,13,43,22), (9,13,16,15), (9,13,16,15), (9,13,12,14), (9,13,12,14), (9,13,12,14),
  (9,13,12,14), (9,13,12,14), (9,13,12,14), (9,13,12,14), (12,14,56,25), (4,12,12,14), (4,12,12,14), (4,12,56,25),
  (4,12,47,23), (4,12,47,23), (4,12,47,23), (47,23,167,45), (27,18,175,46), (27,18,175,46), (19,16,27,18), (8,13,19,16),
  (8,13,27,18), (8,13,27,18), (3,12,8,13), (3,12,8,13), (3,12,8,13), (3,12,8,13), (3,12,8,13), (3,12,23,17),
  (26,18,38,21), (26,18,38,21), (26,18,38,21), (38,21,65,27), (7,13,38,21), (2,12,7,13), (2,12,7,13), (2,12,7,13),
  (1,12,2,12), (1,12,7,13), (1,12,11,14), (1,12,11,14), (1,12,11,14), (1,12,11,14), (34,20,79,30), (34,20,79,30),
  (34,20,55,25), (10,14,55,25), (10,14,55,25), (10,14,22,17), (10,14,22,17), (10,14,18,16), (10,14,18,16), (18,16,22,17),
  (18,16,22,17), (25,18,33,20), (25,18,33,20), (6,13,14,15), (6,13,14,15), (6,13,14,15), (6,13,14,15), (14,15,17,16),
  (14,15,17,16), (14,15,17,16), (14,15,17,16), (17,16,37,21), (17,16,37,21), (17,16,37,21), (5,13,13,15), (5,13,13,15),
  (5,13,13,15), (5,13,13,15), (5,13,13,15), (5,13,13,15), (5,13,13,15), (5,13,13,15), (5,13,30,19), (5,13,30,19),
  (30,19,78,30), (30,19,89,32), (30,19,110,36), (54,25,207,51), (54,25,207,51), (54,25,188,48), (9,14,21,17), (9,14,21,17),
  (9,14,21,17), (9,14,21,17), (9,14,21,17), (9,14,21,17), (9,14,21,17), (4,13,9,14), (4,13,9,14), (4,13,9,14),
  (4,13,32,20), (4,13,20,17), (4,13,20,17), (12,15,20,17), (12,15,20,17), (20,17,24,18), (3,13,20,17), (3,13,16,16),
  (3,13,16,16), (3,13,20,17), (3,13,20,17), (3,13,8,14), (8,14,24,18), (8,14,24,18), (8,14,24,18), (8,14,40,22),
  (8,14,35,21), (35,21,40,22), (35,21,40,22), (2,13,28,19), (2,13,28,19), (2,13,35,21), (1,13,2,13), (1,13,19,17),
  (7,14,19,17), (7,14,19,17), (7,14,19,17), (7,14,19,17), (58,26,93,33), (58,26,93,33), (58,26,81,31), (58,26,81,31),
  (11,15,58,26), (11,15,58,26), (58,26,81,31), (44,23,58,26), (15,16,27,19), (10,15,15,16), (10,15,27,19), (10,15,27,19),
  (10,15,23,18), (10,15,23,18), (10,15,23,18), (10,15,23,18), (10,15,39,22), (6,14,10,15), (6,14,10,15), (6,14,10,15),
  (6,14,10,15), (6,14,53,25), (6,14,53,25), (6,14,53,25), (6,14,71,29), (71,29,87,32), (71,29,87,32), (52,25,71,29),
  (5,14,52,25), (5,14,18,17), (5,14,18,17), (5,14,18,17), (5,14,18,17), (5,14,14,16), (5,14,14,16), (5,14,14,16),
  (14,16,18,17), (22,18,76,30), (22,18,76,30), (22,18,163,45), (17,17,22,18), (17,17,47,24), (17,17,107,36), (17,17,107,36),
  (13,16,17,17), (13,16,17,17), (13,16,17,17), (13,16,17,17), (34,21,56,26), (34,21,70,29), (9,15,34,21), (9,15,34,21),
  (9,15,34,21), (9,15,75,30), (9,15,75,30), (9,15,75,30), (9,15,33,21), (4,14,9,15), (4,14,9,15), (9,15,33,21),
  (9,15,33,21), (9,15,33,21), (33,21,51,25), (33,21,51,25), (51,25,80,31), (51,25,80,31), (51,25,80,31), (12,16,51,25),
  (12,16,51,25), (12,16,51,25), (12,16,121,38), (12,16,30,20), (12,16,30,20), (12,16,30,20), (12,16,21,18), (12,16,21,18),
  (3,14,12,16), (3,14,12,16), (3,14,12,16), (3,14,12,16), (3,14,12,16), (3,14,12,16), (12,16,30,20), (12,16,41,23),
  (12,16,41,23), (41,23,50,25), (41,23,50,25), (8,15,41,23), (8,15,41,23), (8,15,16,17), (8,15,16,17), (2,14,8,15),
  (2,14,8,15), (2,14,8,15), (2,14,8,15), (2,14,8,15), (1,14,2,14), (1,14,20,18), (1,14,20,18), (1,14,106,36),
  (1,14,106,36), (1,14,60,27), (7,15,49,25), (7,15,24,19), (7,15,24,19), (7,15,24,19), (7,15,24,19), (7,15,24,19),
  (24,19,29,20), (24,19,29,20), (24,19,29,20), (24,19,29,20), (24,19,29,20), (29,20,79,31), (11,16,29,20), (11,16,29,20),
  (11,16,29,20), (11,16,29,20), (11,16,63,28), (11,16,63,28), (19,18,63,28), (19,18,63,28), (63,28,68,29), (28,20,63,28),
  (15,17,28,20), (6,15,15,17), (6,15,15,17), (6,15,15,17), (6,15,15,17), (6,15,10,16), (6,15,10,16), (10,16,15,17),
  (10,16,15,17), (10,16,15,17), (10,16,46,24), (40,23,63,28), (5,15,35,22), (5,15,35,22), (40,23,48,25), (40,23,48,25),
  (40,23,45,24), (45,24,48,25), (23,19,45,24), (23,19,45,24), (23,19,45,24), (23,19,45,24), (23,19,27,20), (14,17,23,19),
  (14,17,27,20), (14,17,27,20), (14,17,27,20), (14,17,18,18), (14,17,18,18), (4,15,18,18), (4,15,18,18), (18,18,104,36),
  (18,18,104,36), (26,20,141,42), (9,16,13,17), (9,16,13,17), (13,17,274,60), (13,17,22,19), (17,18,22,19), (17,18,22,19),
  (17,18,22,19), (17,18,22,19), (3,15,22,19), (3,15,44,24), (3,15,44,24), (3,15,67,29), (3,15,39,23), (3,15,39,23),
  (3,15,124,39), (3,15,124,39), (3,15,25,20), (3,15,25,20), (124,39,330,67), (2,15,58,27), (2,15,58,27), (2,15,58,27),
  (1,15,2,15), (1,15,58,27), (1,15,58,27), (1,15,8,16), (1,15,8,16), (1,15,8,16), (8,16,12,17), (34,22,38,23),
  (34,22,38,23), (34,22,53,26), (34,22,53,26), (34,22,53,26), (7,16,34,22), (7,16,34,22), (7,16,34,22), (7,16,16,18),
  (7,16,16,18), (7,16,16,18), (16,18,21,19), (16,18,21,19), (16,18,47,25), (47,25,77,31), (47,25,82,32), (47,25,82,32),
  (47,25,82,32), (20,19,47,25), (20,19,33,22), (20,19,33,22), (20,19,47,25), (20,19,30,21), (20,19,30,21), (30,21,62,28),
  (30,21,62,28), (30,21,81,32), (30,21,128,40), (6,16,128,40), (6,16,11,17), (6,16,11,17), (6,16,11,17), (6,16,11,17),
  (6,16,24,20), (24,20,56,27), (24,20,37,23), (24,20,37,23), (24,20,37,23), (10,17,24,20), (10,17,24,20), (10,17,24,20),
  (5,16,10,17), (5,16,10,17), (5,16,10,17), (5,16,10,17), (5,16,10,17), (5,16,15,18), (5,16,15,18), (5,16,15,18),
  (5,16,15,18), (5,16,15,18), (32,22,41,24), (32,22,41,24), (32,22,41,24), (41,24,108,37), (41,24,108,37), (28,21,41,24),
  (28,21,41,24), (28,21,41,24), (28,21,66,29), (28,21,66,29), (28,21,55,27), (28,21,55,27), (28,21,55,27), (55,27,69,30),
  (55,27,69,30), (55,27,69,30), (55,27,139,42), (50,26,55,27), (50,26,55,27), (50,26,55,27), (50,26,55,27), (36,23,55,27),
  (36,23,285,62), (36,23,285,62), (36,23,207,52), (4,16,36,23), (4,16,23,20), (4,16,14,18), (4,16,14,18), (4,16,14,18),
  (4,16,14,18), (14,18,23,20), (14,18,23,20), (14,18,23,20), (14,18,23,20), (23,20,61,28), (3,16,9,17), (3,16,9,17),
  (3,16,9,17), (3,16,9,17), (9,17,13,18), (9,17,13,18), (13,18,18,19), (13,18,18,19), (13,18,18,19), (13,18,27,21),
  (27,21,35,23), (2,16,27,21), (2,16,40,24), (2,16,40,24), (2,16,17,19), (2,16,17,19), (1,16,2,16), (1,16,17,19),
  (1,16,26,21), (1,16,22,20), (22,20,26,21), (22,20,26,21), (22,20,26,21), (8,17,45,25), (8,17,45,25), (8,17,45,25),
  (8,17,45,25), (12,18,45,25), (12,18,45,25), (12,18,45,25), (12,18,48,26), (48,26,345,69), (48,26,121,39), (121,39,228,55),
  (7,17,121,39), (7,17,121,39), (7,17,121,39), (7,17,121,39), (126,40,132,41), (120,39,126,40), (25,21,63,29), (25,21,63,29),
  (25,21,63,29), (25,21,63,29), (59,28,63,29), (44,25,59,28), (44,25,59,28), (16,19,44,25), (16,19,39,24), (16,19,39,24),
  (16,19,39,24), (16,19,39,24), (16,19,21,20), (16,19,21,20), (16,19,21,20), (16,19,21,20), (16,19,21,20), (16,19,21,20),
  (16,19,21,20), (16,19,21,20), (16,19,21,20), (21,20,43,25), (21,20,73,31), (21,20,73,31), (21,20,84,33), (21,20,34,23),
  (34,23,84,33), (34,23,84,33), (34,23,84,33), (34,23,38,24), (34,23,38,24), (34,23,38,24), (34,23,38,24), (6,17,34,23),
  (6,17,34,23), (20,20,34,23), (20,20,34,23), (20,20,34,23), (11,18,20,20), (11,18,20,20), (20,20,38,24), (20,20,38,24),
  (20,20,38,24), (20,20,58,28), (5,17,20,20), (5,17,20,20), (20,20,53,27), (53,27,119,39), (33,23,53,27), (10,18,33,23),
  (10,18,33,23), (33,23,53,27), (33,23,53,27), (33,23,53,27), (33,23,53,27), (33,23,53,27), (15,19,33,23), (15,19,30,22),
  (15,19,30,22), (15,19,33,23), (19,20,57,28), (4,17,19,20), (4,17,19,20), (4,17,19,20), (4,17,24,21), (4,17,72,31),
  (4,17,72,31), (4,17,52,27), (4,17,52,27), (4,17,52,27), (4,17,52,27), (4,17,52,27), (4,17,52,27), (4,17,52,27),
  (4,17,29,22), (29,22,47,26), (52,27,72,31), (52,27,150,44), (3,17,37,24), (3,17,32,23), (32,23,37,24), (32,23,37,24),
  (32,23,104,37), (2,17,32,23), (2,17,9,18), (2,17,9,18), (2,17,14,19), (2,17,14,19), (2,17,14,19), (2,17,28,22),
  (2,17,13,19), (2,17,13,19), (2,17,13,19), (2,17,13,19), (2,17,28,22), (2,17,18,20), (1,17,2,17), (1,17,18,20),
  (1,17,18,20), (1,17,23,21), (41,25,51,27), (41,25,51,27), (41,25,51,27), (41,25,51,27), (41,25,51,27), (41,25,51,27),
  (41,25,51,27), (8,18,41,25), (8,18,27,22), (27,22,31,23), (27,22,31,23), (27,22,31,23), (7,18,17,20), (7,18,12,19),
  (7,18,12,19), (7,18,12,19), (7,18,12,19), (7,18,27,22), (7,18,27,22), (7,18,27,22), (7,18,27,22), (7,18,22,21),
  (7,18,22,21), (7,18,76,32), (7,18,76,32), (7,18,26,22), (7,18,26,22), (7,18,50,27), (7,18,50,27), (7,18,50,27),
  (7,18,35,24), (7,18,35,24), (35,24,55,28), (35,24,55,28), (55,28,93,35), (55,28,93,35), (93,35,116,39), (93,35,110,38),
  (110,38,116,39), (40,25,116,39), (40,25,99,36), (66,30,70,31), (66,30,70,31), (70,31,99,36), (49,27,70,31), (46,26,49,27),
  (46,26,49,27), (49,27,69,31), (69,31,87,34), (69,31,87,34), (45,26,87,34), (45,26,87,34), (45,26,75,32), (6,18,16,20),
  (6,18,16,20), (6,18,16,20), (6,18,16,20), (6,18,16,20), (6,18,16,20), (6,18,16,20), (6,18,16,20), (16,20,25,22),
  (16,20,45,26), (45,26,102,37), (5,18,45,26), (5,18,45,26), (5,18,11,19), (5,18,11,19), (5,18,11,19), (5,18,11,19),
  (21,21,60,29), (21,21,60,29), (21,21,60,29), (21,21,48,27), (21,21,48,27), (10,19,21,21), (10,19,48,27), (10,19,60,29),
  (10,19,60,29), (10,19,20,21), (10,19,20,21), (20,21,54,28), (20,21,54,28), (20,21,60,29), (20,21,60,29), (64,30,86,34),
  (39,25,64,30), (39,25,64,30), (39,25,64,30), (39,25,92,35), (39,25,92,35), (39,25,44,26), (39,25,44,26), (4,18,39,25),
  (4,18,44,26), (4,18,44,26), (4,18,44,26), (4,18,44,26), (4,18,44,26), (34,24,74,32), (15,20,34,24), (15,20,34,24),
  (15,20,34,24), (15,20,34,24), (3,18,34,24), (3,18,43,26), (3,18,43,26), (3,18,43,26), (3,18,19,21), (3,18,19,21),
  (3,18,19,21), (3,18,19,21), (19,21,38,25), (19,21,24,22), (24,22,38,25), (24,22,30,23), (24,22,30,23), (2,18,24,22),
  (2,18,9,19)
]

private def checkWitnessRow (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  if zeroSet.elem n then exactCount n == 0
  else if oneSet.elem n then exactCount n == 1
  else
    let (k1, t1, k2, t2) := w
    0 < k1 && k1 < k2 && k2 < n && k2 ≤ 345 &&
      primeTree.get 9 (k1 - 1) + piTree.get 10 (n - k1) == t1 * (t1 + 1) / 2 &&
      primeTree.get 9 (k2 - 1) + piTree.get 10 (n - k2) == t2 * (t2 + 1) / 2

private def checkRows : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => checkWitnessRow n w && checkRows (n + 1) ws

set_option maxRecDepth 8192 in
private theorem witnesses_length : witnesses.length = 1001 := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem all_rows_ok : checkRows 0 witnesses = true := by decide

private theorem checkRows_get :
    ∀ (ws : List (ℕ × ℕ × ℕ × ℕ)) (start idx : ℕ),
    idx < ws.length → checkRows start ws = true →
    checkWitnessRow (start + idx) (ws.getD idx (0, 0, 0, 0)) = true
  | [], _, _, hidx, _ => absurd hidx (by simp)
  | w :: ws, start, 0, _, h => by
    unfold checkRows at h
    simp only [Bool.and_eq_true] at h
    simpa using h.1
  | w :: ws, start, idx + 1, hidx, h => by
    unfold checkRows at h
    simp only [Bool.and_eq_true] at h
    have ih := checkRows_get ws (start + 1) idx (by simpa using hidx) h.2
    have hadd : start + 1 + idx = start + (idx + 1) := by omega
    rw [hadd] at ih
    simpa using ih

open Classical in
private theorem two_le_a_of_witnesses {n k1 t1 k2 t2 : ℕ}
    (hn : n ≤ 1000) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk2n : k2 < n) (hk2le : k2 ≤ 345)
    (h1 : primeTree.get 9 (k1 - 1) + piTree.get 10 (n - k1) = t1 * (t1 + 1) / 2)
    (h2 : primeTree.get 9 (k2 - 1) + piTree.get 10 (n - k2) = t2 * (t2 + 1) / 2) :
    2 ≤ a n := by
  unfold a
  have hmem1 : k1 ∈ (Finset.Ioo 0 n).filter (fun k =>
      ∃ t : ℕ, prime k + Nat.primeCounting (n - k) = t * (t + 1) / 2) := by
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨hk1, by omega⟩, t1, ?_⟩
    rw [← primeTree_get (by omega) (by omega), ← piTree_get (by omega)]
    exact h1
  have hmem2 : k2 ∈ (Finset.Ioo 0 n).filter (fun k =>
      ∃ t : ℕ, prime k + Nat.primeCounting (n - k) = t * (t + 1) / 2) := by
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, hk2n⟩, t2, ?_⟩
    rw [← primeTree_get (by omega) (by omega), ← piTree_get (by omega)]
    exact h2
  have hsub : ({k1, k2} : Finset ℕ) ⊆ (Finset.Ioo 0 n).filter (fun k =>
      ∃ t : ℕ, prime k + Nat.primeCounting (n - k) = t * (t + 1) / 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hcard : ({k1, k2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  calc
    2 = ({k1, k2} : Finset ℕ).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

end OMA.P_oeis_a238405_R1_H1

theorem OMA.solution : OMA.R_oeis_a238405_R1.H1 := by
  intro n hn
  have hrow := OMA.P_oeis_a238405_R1_H1.checkRows_get
    OMA.P_oeis_a238405_R1_H1.witnesses 0 n
    (by rw [OMA.P_oeis_a238405_R1_H1.witnesses_length]; omega)
    OMA.P_oeis_a238405_R1_H1.all_rows_ok
  simp only [Nat.zero_add] at hrow
  unfold OMA.P_oeis_a238405_R1_H1.checkWitnessRow at hrow
  by_cases hz : OMA.P_oeis_a238405_R1_H1.zeroSet.elem n = true
  · simp only [hz, ↓reduceIte, beq_iff_eq] at hrow
    rw [List.elem_iff] at hz
    have hle6 : n ≤ 6 := by
      simp only [OMA.P_oeis_a238405_R1_H1.zeroSet, List.mem_cons, List.not_mem_nil, or_false] at hz
      omega
    have ha0 : OMA.S_oeis_a238405.a n = 0 := by
      rw [← OMA.P_oeis_a238405_R1_H1.exactCount_eq_a (by omega), hrow]
    refine ⟨fun h6 => by omega, ?_⟩
    rw [ha0]
    simp only [Nat.zero_ne_one, false_iff, Finset.mem_insert, Finset.mem_singleton]
    simp only [OMA.P_oeis_a238405_R1_H1.zeroSet, List.mem_cons, List.not_mem_nil, or_false] at hz
    omega
  · have hzf : OMA.P_oeis_a238405_R1_H1.zeroSet.elem n = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hrow
    by_cases ho : OMA.P_oeis_a238405_R1_H1.oneSet.elem n = true
    · simp only [ho, ↓reduceIte, beq_iff_eq] at hrow
      rw [List.elem_iff] at ho
      have hle158 : n ≤ 158 := by
        simp only [OMA.P_oeis_a238405_R1_H1.oneSet, List.mem_cons, List.not_mem_nil, or_false] at ho
        omega
      have ha1 : OMA.S_oeis_a238405.a n = 1 := by
        rw [← OMA.P_oeis_a238405_R1_H1.exactCount_eq_a hle158, hrow]
      refine ⟨fun _ => by omega, ?_⟩
      rw [ha1]
      simp only [true_iff, Finset.mem_insert, Finset.mem_singleton]
      simp only [OMA.P_oeis_a238405_R1_H1.oneSet, List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
    · have hof : OMA.P_oeis_a238405_R1_H1.oneSet.elem n = false := Bool.eq_false_iff.mpr ho
      simp only [hof, Bool.false_eq_true, ↓reduceIte] at hrow
      rcases hval : OMA.P_oeis_a238405_R1_H1.witnesses.getD n (0, 0, 0, 0) with ⟨k1, t1, k2, t2⟩
      rw [hval] at hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
      obtain ⟨⟨⟨⟨⟨hk1, hk12⟩, hk2n⟩, hk2le⟩, h1⟩, h2⟩ := hrow
      have ha2 := OMA.P_oeis_a238405_R1_H1.two_le_a_of_witnesses hn hk1 hk12 hk2n hk2le h1 h2
      refine ⟨fun _ => by omega, ?_⟩
      constructor
      · intro h1eq; omega
      · intro hmem
        exfalso
        apply ho
        rw [List.elem_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        simp only [OMA.P_oeis_a238405_R1_H1.oneSet, List.mem_cons, List.not_mem_nil, or_false]
        omega
