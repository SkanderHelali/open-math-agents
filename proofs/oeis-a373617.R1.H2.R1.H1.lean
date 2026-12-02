import OMAReductions.R_oeis_a373617_R1_H2_R1

-- Step oeis-a373617.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a373617.R1.H2.R1
-- Credit: @SkanderHelali
-- H1 := ∀ n : ℕ, 10^8 < n →   ((n%5=4 ∧ n < 13060694016) ∨ (n%5=1 ∧ n < 3265173504)) → IsRepresentable n

/-!
Finite ranges of A373617 in the two split classes modulo 5.

Most of the range is covered by the window lemmas of the reduction (`scaled_window`). The
integers between consecutive windows are covered by a residue sieve in the style of
the merged upstream proof `proofs/oeis-a373617.R1.H1.lean` (from which `HasSpan`, `chain`,
`spanCheck`, `repeatMask` and their soundness lemmas are adapted, Apache-2.0), here indexed by
`n / 5` inside one class modulo 5 and with moduli `5 * m`.
-/

namespace OMA_A373617_Gaps
open Finset OMA.S_oeis_a373617

private def HasSpan (m : ℕ) : Prop :=
  0 < m ∧ ∀ n < 2 * m, ∃ ds ⊆ m.divisors, ∑ d ∈ ds, d = n

private theorem span_one : HasSpan 1 := by
  refine ⟨by decide, fun n hn => ?_⟩
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨∅, empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private theorem span_mul {m b : ℕ} (hm : HasSpan m) (hb : 0 < b)
    (hb' : b ≤ 2 * m) : HasSpan (m * b) := by
  have hp : 0 < m * b := Nat.mul_pos hm.1 hb
  refine ⟨hp, fun n hn => ?_⟩
  have hr := Nat.mod_lt n hb
  have hq : n / b < 2 * m := (Nat.div_lt_iff_lt_mul hb).mpr (by
    rw [mul_assoc]
    exact hn)
  obtain ⟨rs, hrs, hsumr⟩ := hm.2 (n % b) (hr.trans_le hb')
  obtain ⟨qs, hqs, hsumq⟩ := hm.2 (n / b) hq
  refine ⟨rs ∪ qs.image (b * ·), ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_union, Finset.mem_image] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hp.ne'⟩
    rcases hd with hd | ⟨p, hpd, rfl⟩
    · exact (Nat.dvd_of_mem_divisors (hrs hd)).mul_right _
    · rw [Nat.mul_comm m b]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hqs hpd))
  · have hd : Disjoint rs (qs.image (b * ·)) := by
      apply Finset.disjoint_left.mpr
      intro d hrd hqd
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hqd
      have hpos := Nat.pos_of_mem_divisors (hqs hq)
      have hle := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hrd
      have hge := Nat.le_mul_of_pos_right b hpos
      change b * q ≤ ∑ t ∈ rs, t at hle
      omega
    rw [Finset.sum_union hd, Finset.sum_image (fun a _ c _ he =>
      Nat.eq_of_mul_eq_mul_left hb he), ← Finset.mul_sum, hsumq, hsumr]
    exact Nat.mod_add_div n b

private theorem span_two_pow (a : ℕ) : HasSpan (2 ^ a) := by
  induction a with
  | zero => exact span_one
  | succ a ih =>
    rw [pow_succ]
    exact span_mul ih (by decide) (by have := ih.1; omega)

private def chain : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, b, q => decide (0 < q ∧ q ≤ 2 * b)
  | fuel + 1, ds, b, q =>
    if q ≤ 2*b then q != 0 else
    match ds with
    | [] => false
    | p :: tail =>
      if 1 < p ∧ p ≤ 2*b then
        if q % p == 0 then chain fuel ds (b*p) (q/p) else chain fuel tail b q
      else false

private theorem chain_sound (fuel : ℕ) (ds : List ℕ) (m q : ℕ)
    (hm : HasSpan m) (hc : chain fuel ds m q = true) : HasSpan (m*q) := by
  induction fuel generalizing ds m q with
  | zero =>
    have h := of_decide_eq_true hc
    exact span_mul hm h.1 h.2
  | succ fuel ih =>
    unfold chain at hc
    split at hc
    · rename_i hq
      have : q ≠ 0 := by simpa using hc
      exact span_mul hm (Nat.pos_of_ne_zero this) hq
    · cases ds with
      | nil => simp at hc
      | cons p tail =>
        dsimp only at hc
        split at hc
        · rename_i hp
          split at hc
          · rename_i hd
            have e : m * p * (q / p) = m*q := by
              rw [mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd))]
            exact e ▸ ih _ _ _ (span_mul hm (by omega) hp.2) hc
          · exact ih _ _ _ hm hc
        · simp at hc

private def spanCheck (n : ℕ) : Bool :=
  let b : ℕ := 2 ^ (n ^^^ (n - 1)).log2
  n % b == 0 && chain 44 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] b (n / b)

private theorem spanCheck_sound {n : ℕ} (h : spanCheck n = true) : HasSpan n := by
  let a := (n ^^^ (n - 1)).log2
  change (n % 2^a == 0 && chain 44 _ (2^a) (n / 2^a)) = true at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  have eq : 2^a * (n / 2^a) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)
  exact eq ▸ chain_sound _ _ _ _ (span_two_pow a) h.2

private theorem fold_or_bit {α : Type} (xs : List α) (f : α → ℕ) (i acc : ℕ) :
    (xs.foldl (fun a x => a ||| f x) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨y, hy, hy'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · exact Or.inr ⟨y, Or.inr hy, hy'⟩
    · rintro (h | ⟨_, rfl | hy, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨_, hy, h⟩

private def radix (k : ℕ) : ℕ := 1 <<< k

private theorem radix_eq (k : ℕ) : radix k = 2 ^ k := by
  simp [radix, Nat.shiftLeft_eq]

private theorem radix_pos (k : ℕ) : 0 < radix k := by rw [radix_eq]; positivity

/-- Repeat a mask as base `2^m` digits. The geometric sum builds all copies at once. -/
private def repeatMask (m copies bits : ℕ) : ℕ :=
  bits * ((radix (m * copies) - 1) / (radix m - 1))

private theorem repeat_succ {m copies bits : ℕ} (hm : 0 < m) (hbits : bits < 2 ^ m) :
    repeatMask m (copies+1) bits = (repeatMask m copies bits <<< m) ||| bits := by
  have ht : 2 ≤ (2:ℕ)^m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ m)
  rw [← Nat.shiftLeft_add_eq_or_of_lt hbits, Nat.shiftLeft_eq]
  simp only [repeatMask, radix_eq, Nat.pow_mul]
  rw [← Nat.geomSum_eq ht, ← Nat.geomSum_eq ht, geom_sum_succ, Nat.mul_add]
  ring

private theorem repeat_bit {m copies bits i : ℕ} (hm : 0 < m) (hbits : bits < 2 ^ m)
    (hi : i < copies*m) : (repeatMask m copies bits).testBit i = bits.testBit (i%m) := by
  induction copies generalizing i with
  | zero => simp at hi
  | succ copies ih =>
    rw [repeat_succ hm hbits, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : i < m
    · simp [show ¬ m ≤ i by omega, Nat.mod_eq_of_lt h]
    · have hm' : m ≤ i := Nat.le_of_not_gt h
      have htr : i - m < copies * m := by rw [Nat.succ_mul] at hi; omega
      have hzero : bits.testBit i = false := Nat.testBit_eq_false_of_lt
        (hbits.trans_le (Nat.pow_le_pow_right (by decide) hm'))
      have he : (i-m)%m = i%m := by
        have he' : i = (i-m)+m := by omega
        conv_rhs => rw [he', Nat.add_mod_right]
      simp [hm', hzero, ih htr, he]

private theorem polygonal_mono : Monotone polygonal := by
  intro a b hab
  unfold polygonal
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (by omega))

private theorem represent_of_span {p k n : ℕ} (hspan : HasSpan p) (he : p + polygonal k = n) :
    IsRepresentable n := ⟨p, k, ⟨hspan.1, fun t ht => hspan.2 t (by have := hspan.1; omega)⟩, he⟩

/-- A polygonal number in the right class modulo a spanning modulus, at the right distance. -/
private theorem represent_mod {M k n : ℕ} (hs : HasSpan M) (hc : polygonal k ≡ n [MOD M])
    (h1 : polygonal k + M ≤ n) (h2 : n ≤ polygonal k + 2*M*M) : IsRepresentable n := by
  have hm := hs.1
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hc
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      simp at hq
      omega
    · exact h
  have hqb : q ≤ 2*M := by
    have e : M*(2*M) = 2*M*M := by ring
    have hle : M*q ≤ M*(2*M) := by rw [← hq, e]; omega
    exact Nat.le_of_mul_le_mul_left hle hm
  exact represent_of_span (k := k) (span_mul hs hq0 hqb) (by omega)

/-- The bit of index `k`: the class of `polygonal k / 5` modulo `m`, when `polygonal k` is in
the class `c` modulo 5. -/
private def seedBit (c m k : ℕ) : ℕ :=
  if polygonal k % 5 = c then radix ((polygonal k / 5) % m) else 0

/-- The union of `seedBit` over `start ≤ k < start + count`, by halving (logarithmic depth). -/
private def seedMask (c m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, start, count => if count = 0 then 0 else seedBit c m start
  | fuel + 1, start, count =>
    if count ≤ 1 then (if count = 0 then 0 else seedBit c m start)
    else seedMask c m fuel start (count / 2) ||| seedMask c m fuel (start + count / 2) (count - count / 2)

private theorem seedMask_bit {c m fuel start count i : ℕ}
    (h : (seedMask c m fuel start count).testBit i = true) :
    ∃ k, start ≤ k ∧ k < start + count ∧ (seedBit c m k).testBit i = true := by
  induction fuel generalizing start count with
  | zero =>
    unfold seedMask at h
    split at h
    · simp at h
    · exact ⟨start, le_rfl, by omega, h⟩
  | succ fuel ih =>
    unfold seedMask at h
    split at h
    · split at h
      · simp at h
      · exact ⟨start, le_rfl, by omega, h⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨k, h1, h2, h3⟩ := ih h
        exact ⟨k, h1, by omega, h3⟩
      · obtain ⟨k, h1, h2, h3⟩ := ih h
        exact ⟨k, by omega, by omega, h3⟩

private abbrev Entry := ℕ × ℕ × ℕ

private def entryValid (L U : ℕ) (entry : Entry) : Bool :=
  let (m, start, count) := entry
  spanCheck (5*m) &&
    decide (polygonal (start+count-1) + 5*m ≤ L ∧ U ≤ polygonal start + 2*(5*m)*(5*m))

/-- Repeat the residue mask of an entry, aligning its bit zero to the first index tested. -/
private def oneMask (c B C : ℕ) (entry : Entry) : ℕ :=
  let (m, start, count) := entry
  let first := B % m
  let copies := (C + first) / m + 1
  (repeatMask m copies (seedMask c m 40 start count % radix m)) >>> first

private def coverage (c B C : ℕ) (entries : List Entry) : ℕ :=
  entries.foldl (fun a x => a ||| oneMask c B C x) 0

private theorem mask_sound {c L U B C n : ℕ} {entries : List Entry}
    (data_ok : entries.all (entryValid L U) = true)
    (hlo : L ≤ n) (hhi : n ≤ U) (hc : n % 5 = c) (hB : B ≤ n / 5) (hC : n / 5 - B < C)
    (hbit : (coverage c B C entries).testBit (n / 5 - B) = true) : IsRepresentable n := by
  obtain ⟨⟨m,start,count⟩, heMem, he⟩ := ((fold_or_bit _ _ _ _).mp hbit).resolve_left (by simp)
  have hpass := List.all_eq_true.mp data_ok _ heMem
  simp only [entryValid, Bool.and_eq_true, decide_eq_true_eq] at hpass
  have hs := spanCheck_sound hpass.1
  unfold oneMask at he
  dsimp only at he
  have hm : 0 < m := by have := hs.1; omega
  have hi : B%m+(n/5-B) < ((C + B%m)/m+1)*m := by
    have hr := Nat.mod_lt (C+B%m) hm
    have hd := Nat.mod_add_div' (C+B%m) m
    rw [Nat.add_mul, one_mul]
    omega
  rw [Nat.testBit_shiftRight, repeat_bit hm (by rw [← radix_eq]; exact Nat.mod_lt _ (radix_pos _)) hi,
    radix_eq, Nat.testBit_mod_two_pow, Nat.mod_add_mod, Nat.add_sub_of_le hB] at he
  simp only [Nat.mod_lt _ hm, decide_true, Bool.true_and] at he
  obtain ⟨k, hk1, hk2, hk⟩ := seedMask_bit he
  have hp1 := polygonal_mono (show k ≤ start+count-1 by omega)
  have hp2 := polygonal_mono hk1
  unfold seedBit at hk
  by_cases h5 : polygonal k % 5 = c
  · rw [if_pos h5] at hk
    have hr : (polygonal k / 5) % m = (n/5) % m := by
      simpa [radix_eq, Nat.testBit_two_pow] using hk
    have h1 : 5 * (polygonal k / 5) ≡ 5 * (n/5) [MOD 5*m] := Nat.ModEq.mul_left' 5 hr
    have h2 := h1.add_left c
    have e1 : c + 5 * (polygonal k / 5) = polygonal k := by omega
    have e2 : c + 5 * (n/5) = n := by omega
    rw [e1, e2] at h2
    exact represent_mod hs h2 (by omega) (by omega)
  · rw [if_neg h5] at hk
    simp at hk

/-- Explicit witnesses `(n, k)` for the integers that the sieve leaves. -/
private def extraBit (c B : ℕ) (x : ℕ × ℕ) : ℕ :=
  if x.1 % 5 = c ∧ B ≤ x.1 / 5 ∧ spanCheck (x.1 - polygonal x.2) = true then radix (x.1 / 5 - B) else 0

private def extraMask (c B : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  xs.foldl (fun a x => a ||| extraBit c B x) 0

private def verify (c B C : ℕ) (data : List Entry) (xs : List (ℕ × ℕ)) : Bool :=
  let ones := radix C - 1
  (ones &&& (ones ^^^ (coverage c B C data ||| extraMask c B xs))) == 0

private theorem verify_sound {c L U B C n : ℕ} {data : List Entry} {xs : List (ℕ × ℕ)}
    (data_ok : data.all (entryValid L U) = true)
    (hlo : L ≤ n) (hhi : n ≤ U) (hc : n % 5 = c) (hB : B ≤ n / 5) (hC : n / 5 - B < C)
    (hb : verify c B C data xs = true) : IsRepresentable n := by
  by_cases h : (coverage c B C data).testBit (n / 5 - B) = true
  · exact mask_sound data_ok hlo hhi hc hB hC h
  · have hbit : (coverage c B C data).testBit (n / 5 - B) = false := Bool.eq_false_of_not_eq_true h
    by_cases hx : (extraMask c B xs).testBit (n / 5 - B) = true
    · obtain ⟨x, _, hxb⟩ := ((fold_or_bit _ _ _ _).mp hx).resolve_left (by simp)
      unfold extraBit at hxb
      by_cases hcond : x.1 % 5 = c ∧ B ≤ x.1 / 5 ∧ spanCheck (x.1 - polygonal x.2) = true
      · rw [if_pos hcond] at hxb
        have hidx : x.1 / 5 - B = n / 5 - B := by
          simpa [radix_eq, Nat.testBit_two_pow] using hxb
        have hn : x.1 = n := by omega
        have hs := spanCheck_sound hcond.2.2
        have := hs.1
        exact represent_of_span (k := x.2) hs (by omega)
      · rw [if_neg hcond] at hxb
        simp at hxb
    · have hxbit : (extraMask c B xs).testBit (n / 5 - B) = false := Bool.eq_false_of_not_eq_true hx
      exfalso
      have hz : (radix C - 1 &&& (radix C - 1 ^^^ (coverage c B C data ||| extraMask c B xs))) = 0 := by
        simpa [verify] using hb
      have hg : (radix C - 1 &&& (radix C - 1 ^^^ (coverage c B C data ||| extraMask c B xs))).testBit
          (n / 5 - B) = true := by
        simp [radix_eq, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, hC, hbit, hxbit]
      rw [hz] at hg
      simp at hg

/-- One window of the reduction, at scale `16^0`. -/
private theorem win (a b s W lo hi n : ℕ) (ha : 1 ≤ a) (base : 5 ≤ s) (shape : 2^a*3^b = s)
    (weight : 6*(∑ i ∈ Finset.range (a+1), 2^i)*(∑ i ∈ Finset.range (b+1), 3^i) = W)
    (elo : 54*s^2 = lo) (ehi : 5*s*W = hi)
    (cl : (n%5=4 ∧ (s%5=2 ∨ s%5=3)) ∨ (n%5=1 ∧ (s%5=1 ∨ s%5=4)))
    (low : lo ≤ n) (high : n ≤ hi) : IsRepresentable n := by
  subst elo ehi
  apply PracticalTetradecagonal.scaled_window a b s W 0 n ha base shape
  · rw [← shape, PracticalTetradecagonal.five_sigma]
    exact weight
  · exact cl
  · simpa using low
  · simpa using high

private def data_4_0 : List Entry := [
  (1728, 0, 4370), (2048, 0, 4370), (1620, 0, 4370), (1600, 0, 4370), (1800, 0, 4370), (2844, 0, 4370),
  (3264, 0, 4370)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_4_0_ok : data_4_0.all (entryValid 114566404 114791254) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_4_0_0 :
    verify 4 22913280 44971 data_4_0 [] = true := by
  decide +kernel

private theorem band_4_0 (n : ℕ) (hl : 114566404 ≤ n) (hu : n ≤ 114791254) (hc : n % 5 = 4) : IsRepresentable n := by
  exact verify_sound data_4_0_ok hl hu hc (by omega) (by omega) cert_4_0_0

private def data_1_1 : List Entry := [
  (3456, 0, 8749), (4374, 0, 8749), (4844, 0, 8749)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_1_1_ok : data_1_1.all (entryValid 459164161 459165021) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_1_1_0 :
    verify 1 91832832 173 data_1_1 [] = true := by
  decide +kernel

private theorem band_1_1 (n : ℕ) (hl : 459164161 ≤ n) (hu : n ≤ 459165021) (hc : n % 5 = 1) : IsRepresentable n := by
  exact verify_sound data_1_1_ok hl hu hc (by omega) (by omega) cert_1_1_0

private def data_4_1 : List Entry := [
  (2048, 0, 4890), (1800, 0, 4890), (1920, 0, 4890), (2592, 0, 4890), (2000, 0, 4890), (2160, 0, 4890),
  (1944, 0, 4890), (2500, 0, 4890), (2250, 0, 4890), (3200, 0, 4890), (3576, 0, 4890), (1840, 0, 4890)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_4_1_ok : data_4_1.all (entryValid 143423464 161243134) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_4_1_0 :
    verify 4 28684692 3563935 data_4_1 [] = true := by
  decide +kernel

private theorem band_4_1 (n : ℕ) (hl : 143423464 ≤ n) (hu : n ≤ 161243134) (hc : n % 5 = 4) : IsRepresentable n := by
  exact verify_sound data_4_1_ok hl hu hc (by omega) (by omega) cert_4_1_0

private def data_4_2 : List Entry := [
  (3072, 0, 6626), (2700, 0, 6626), (2880, 0, 6626), (3000, 0, 6626), (3888, 0, 6626), (2916, 0, 6626),
  (3200, 0, 6626), (3240, 0, 6626), (3600, 0, 6626), (2718, 0, 6626), (2988, 0, 6626), (4484, 0, 6626),
  (4050, 0, 6626), (3840, 0, 6626), (3750, 0, 6626)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_4_2_ok : data_4_2.all (entryValid 263347204 362797054) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_4_2_0 :
    verify 4 52669440 19889971 data_4_2 [] = true := by
  decide +kernel

private theorem band_4_2 (n : ℕ) (hl : 263347204 ≤ n) (hu : n ≤ 362797054) (hc : n % 5 = 4) : IsRepresentable n := by
  exact verify_sound data_4_2_ok hl hu hc (by omega) (by omega) cert_4_2_0

private def data_4_3 : List Entry := [
  (4608, 0, 11215), (4050, 0, 11215), (5832, 0, 11215), (4320, 0, 11215), (4096, 0, 11215), (4500, 0, 11215),
  (5120, 0, 11215), (4374, 0, 11215), (5792, 0, 11215), (4800, 0, 11215), (5400, 0, 11215)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_4_3_ok : data_4_3.all (entryValid 754606084 816293374) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_4_3_0 :
    verify 4 150921216 12337459 data_4_3 [] = true := by
  decide +kernel

private theorem band_4_3 (n : ℕ) (hl : 754606084 ≤ n) (hu : n ≤ 816293374) (hc : n % 5 = 4) : IsRepresentable n := by
  exact verify_sound data_4_3_ok hl hu hc (by omega) (by omega) cert_4_3_0

private def data_4_4 : List Entry := [
  (16200, 0, 44867), (17280, 0, 44867), (16384, 0, 44867), (18000, 0, 44867), (17496, 0, 44867), (17920, 0, 44867),
  (16848, 0, 44867), (17408, 0, 44867), (18192, 0, 44867), (16752, 0, 44867), (17910, 0, 44867), (18080, 0, 44867),
  (18180, 0, 44867), (17088, 0, 44867), (18072, 0, 44867), (16480, 0, 44867), (17600, 0, 44867), (17520, 0, 44867),
  (16176, 0, 44867)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_4_4_ok : data_4_4.all (entryValid 12078120964 13060694014) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_4_4_0 :
    verify 4 2415624192 50000000 data_4_4 [] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_4_4_1 :
    verify 4 2465624192 50000000 data_4_4 [] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_4_4_2 :
    verify 4 2515624192 50000000 data_4_4 [] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_4_4_3 :
    verify 4 2565624192 46514611 data_4_4 [] = true := by
  decide +kernel

private theorem band_4_4 (n : ℕ) (hl : 12078120964 ≤ n) (hu : n ≤ 13060694014) (hc : n % 5 = 4) : IsRepresentable n := by
  by_cases h0 : n / 5 < 2465624192
  · exact verify_sound data_4_4_ok hl hu hc (by omega) (by omega) cert_4_4_0
  by_cases h1 : n / 5 < 2515624192
  · exact verify_sound data_4_4_ok hl hu hc (by omega) (by omega) cert_4_4_1
  by_cases h2 : n / 5 < 2565624192
  · exact verify_sound data_4_4_ok hl hu hc (by omega) (by omega) cert_4_4_2
  exact verify_sound data_4_4_ok hl hu hc (by omega) (by omega) cert_4_4_3

private def data_1_0 : List Entry := [
  (2304, 0, 5607), (2916, 0, 5607), (2160, 0, 5607), (2048, 0, 5607), (3072, 0, 5607), (2560, 0, 5607),
  (3222, 0, 5607), (3808, 0, 5607), (2232, 0, 5607)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_1_0_ok : data_1_0.all (entryValid 188559361 204073341) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_1_0_0 :
    verify 1 37711872 3102797 data_1_0 [] = true := by
  decide +kernel

private theorem band_1_0 (n : ℕ) (hl : 188559361 ≤ n) (hu : n ≤ 204073341) (hc : n % 5 = 1) : IsRepresentable n := by
  exact verify_sound data_1_0_ok hl hu hc (by omega) (by omega) cert_1_0_0

private def data_1_2 : List Entry := [
  (6144, 0, 14670), (5400, 0, 14670), (5760, 0, 14670), (6000, 0, 14670), (5832, 0, 14670), (6480, 0, 14670),
  (6912, 0, 14670), (6750, 0, 14670), (6048, 0, 14670), (6784, 0, 14670), (7236, 0, 14670), (5448, 0, 14670),
  (5500, 0, 14670), (5886, 0, 14670)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_1_2_ok : data_1_2.all (entryValid 1291204801 1451188221) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_1_2_0 :
    verify 1 258240960 31996685 data_1_2 [] = true := by
  decide +kernel

private theorem band_1_2 (n : ℕ) (hl : 1291204801 ≤ n) (hu : n ≤ 1451188221) (hc : n % 5 = 1) : IsRepresentable n := by
  exact verify_sound data_1_2_ok hl hu hc (by omega) (by omega) cert_1_2_0

private def data_1_3 : List Entry := [
  (9216, 0, 22433), (8100, 0, 22433), (8640, 0, 22433), (9000, 0, 22433), (8192, 0, 22433), (10000, 0, 22433),
  (9600, 0, 22433), (9720, 0, 22433), (8960, 0, 22433), (9990, 0, 22433), (8748, 0, 22433), (8244, 0, 22433),
  (8280, 0, 22433), (8136, 0, 22433)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem data_1_3_ok : data_1_3.all (entryValid 3019161601 3265173501) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
private theorem cert_1_3_0 :
    verify 1 603832320 49202381 data_1_3 [] = true := by
  decide +kernel

private theorem band_1_3 (n : ℕ) (hl : 3019161601 ≤ n) (hu : n ≤ 3265173501) (hc : n % 5 = 1) : IsRepresentable n := by
  exact verify_sound data_1_3_ok hl hu hc (by omega) (by omega) cert_1_3_0


private theorem class4 (n : ℕ) (hn : 100000000 < n) (hc : n % 5 = 4) (hb : n < 13060694016) : IsRepresentable n := by
  by_cases h0 : n ≤ 114566400
  · exact win 7 2 1152 19890 71663616 114566400 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h1 : n ≤ 114791255
  · exact band_4_0 n (by omega) (by omega) hc
  by_cases h2 : n ≤ 143423460
  · exact win 1 6 1458 19674 114791256 143423460 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h3 : n ≤ 161243135
  · exact band_4_1 n (by omega) (by omega) hc
  by_cases h4 : n ≤ 263347200
  · exact win 6 3 1728 30480 161243136 263347200 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h5 : n ≤ 362797055
  · exact band_4_2 n (by omega) (by omega) hc
  by_cases h6 : n ≤ 592764480
  · exact win 5 4 2592 45738 362797056 592764480 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h7 : n ≤ 754606080
  · exact win 10 1 3072 49128 509607936 754606080 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h8 : n ≤ 816293375
  · exact band_4_3 n (by omega) (by omega) hc
  by_cases h9 : n ≤ 1316165760
  · exact win 4 5 3888 67704 816293376 1316165760 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h10 : n ≤ 1838453760
  · exact win 9 2 4608 79794 1146617856 1838453760 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h11 : n ≤ 2868469200
  · exact win 3 6 5832 98370 1836660096 2868469200 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h12 : n ≤ 4238438400
  · exact win 8 3 6912 122640 2579890176 4238438400 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h13 : n ≤ 6025622400
  · exact win 2 7 8748 137760 4132485216 6025622400 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h14 : n ≤ 9597139200
  · exact win 7 4 10368 185130 5804752896 9597139200 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h15 : n ≤ 12078120960
  · exact win 12 1 12288 196584 8153726976 12078120960 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inl ⟨hc, by decide⟩) (by omega) (by omega)
  exact band_4_4 n (by omega) (by omega) hc

private theorem class1 (n : ℕ) (hn : 100000000 < n) (hc : n % 5 = 1) (hb : n < 3265173504) : IsRepresentable n := by
  by_cases h0 : n ≤ 145838880
  · exact win 4 4 1296 22506 90699264 145838880 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h1 : n ≤ 188559360
  · exact win 9 1 1536 24552 127401984 188559360 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h2 : n ≤ 204073343
  · exact band_1_0 n (by omega) (by omega) hc
  by_cases h3 : n ≤ 318427200
  · exact win 3 5 1944 32760 204073344 318427200 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h4 : n ≤ 459164160
  · exact win 8 2 2304 39858 286654464 459164160 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h5 : n ≤ 459165023
  · exact band_1_1 n (by omega) (by omega) hc
  by_cases h6 : n ≤ 669309480
  · exact win 2 6 2916 45906 459165024 669309480 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h7 : n ≤ 1057536000
  · exact win 7 3 3456 61200 644972544 1057536000 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h8 : n ≤ 1291204800
  · exact win 1 7 4374 59040 1033121304 1291204800 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h9 : n ≤ 1451188223
  · exact band_1_2 n (by omega) (by omega) hc
  by_cases h10 : n ≤ 2389875840
  · exact win 6 4 5184 92202 1451188224 2389875840 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  by_cases h11 : n ≤ 3019161600
  · exact win 11 1 6144 98280 2038431744 3019161600 n (by decide) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (Or.inr ⟨hc, by decide⟩) (by omega) (by omega)
  exact band_1_3 n (by omega) (by omega) hc

end OMA_A373617_Gaps

theorem OMA.solution : OMA.R_oeis_a373617_R1_H2_R1.H1 := by
  intro n hn h
  have hn' : 100000000 < n := by norm_num at hn; exact hn
  rcases h with ⟨hc, hb⟩ | ⟨hc, hb⟩
  · exact OMA_A373617_Gaps.class4 n hn' hc hb
  · exact OMA_A373617_Gaps.class1 n hn' hc hb
