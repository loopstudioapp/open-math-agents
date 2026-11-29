import OMAReductions.R_oeis_a387907_R1

/-!
Reduction oeis-a387907.R1.H2.R1 of step oeis-a387907.R1.H2 (`2^n` has an odd decimal digit when
`n ≥ 12` and `n mod 500` lies in the 15 listed classes).

Since `2^12500 ≡ 1 (mod 5^6)` and `2^6 ∣ 2^n` for `n ≥ 6`, the last six decimal digits of `2^n`
(that is, `2^n mod 10^6`) depend only on `n mod 12500` once `n ≥ 6`: they equal those of
`2^(n mod 12500 + 12500)`, and `500 ∣ 12500`. The 15 classes mod 500 lift to 375 classes mod 12500;
a kernel computation shows that for 200 of them the last six digits already contain an odd
digit, which settles those outright (about 53 percent of the step). The 175
remaining classes are split, in increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a387907_R1_H2_R1

/-- The first 44 of the 175 classes mod 12500 not settled by the last six decimal digits. -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n → n % 12500 ∈ ([206, 219, 271, 291, 311, 319, 423, 426, 491, 706, 719, 771, 811, 826, 926, 990, 1223, 1343,
    1399, 1466, 1706, 1723, 1843, 1899, 1926, 1991, 2223, 2291, 2319, 2326, 2343, 2423, 2466, 2490,
    2491, 2706, 2719, 2771, 2791, 2811, 2819, 2923, 2926, 2991] : List ℕ) →
  ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

/-- The second 44 of the 175 classes mod 12500 not settled by the last six decimal digits. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → n % 12500 ∈ ([3206, 3219, 3271, 3311, 3326, 3426, 3490, 3723, 3843, 3899, 3966, 4206, 4223, 4343, 4399, 4426,
    4491, 4723, 4791, 4819, 4826, 4843, 4923, 4966, 4990, 4991, 5206, 5219, 5271, 5291, 5311, 5319,
    5423, 5426, 5491, 5706, 5719, 5771, 5811, 5826, 5926, 5990, 6223, 6343] : List ℕ) →
  ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

/-- The third 44 of the 175 classes mod 12500 not settled by the last six decimal digits. -/
def H3 : Prop := ∀ n : ℕ, 12 ≤ n → n % 12500 ∈ ([6399, 6466, 6706, 6723, 6843, 6899, 6926, 6991, 7223, 7291, 7319, 7326, 7343, 7423, 7466, 7490,
    7491, 7706, 7719, 7771, 7791, 7811, 7819, 7923, 7926, 7991, 8206, 8219, 8271, 8311, 8326, 8426,
    8490, 8723, 8843, 8899, 8966, 9206, 9223, 9343, 9399, 9426, 9491, 9723] : List ℕ) →
  ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

/-- The fourth 43 of the 175 classes mod 12500 not settled by the last six decimal digits. -/
def H4 : Prop := ∀ n : ℕ, 12 ≤ n → n % 12500 ∈ ([9791, 9819, 9826, 9843, 9923, 9966, 9990, 9991, 10206, 10219, 10271, 10291, 10311, 10319,
    10423, 10426, 10491, 10706, 10719, 10771, 10811, 10826, 10926, 10990, 11223, 11343, 11399,
    11466, 11706, 11723, 11843, 11899, 11926, 11991, 12223, 12291, 12319, 12326, 12343, 12423,
    12466, 12490, 12491] : List ℕ) →
  ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

lemma digit_mem (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i % 10 → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at h
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one]
    exact List.mem_cons_self
  | succ i ih =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at h
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at h ⊢
    exact ih (x / 10) h

lemma digit_mod (x i : ℕ) (hi : i < 6) : x / 10 ^ i % 10 = x % 1000000 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 1000000 := by
    rw [← pow_succ, show (1000000 : ℕ) = 10 ^ 6 by norm_num]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 1000000),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 2 ^ 12500 % 15625 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) (hn : 6 ≤ n) : 2 ^ n % 1000000 = 2 ^ (n % 12500 + 12500) % 1000000 := by
  have hc : Nat.Coprime 64 15625 := by norm_num
  have h1 : 2 ^ n ≡ 2 ^ (n % 12500 + 12500) [MOD 64] := by
    have a : 64 ∣ 2 ^ n := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact Nat.pow_dvd_pow 2 hn
    have b : 64 ∣ 2 ^ (n % 12500 + 12500) := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)
    exact (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  have h2 : 2 ^ n ≡ 2 ^ (n % 12500 + 12500) [MOD 15625] := by
    unfold Nat.ModEq
    rw [pow_add 2 (n % 12500), Nat.mul_mod (2 ^ (n % 12500)), pow_period, mul_one, Nat.mod_mod]
    conv_lhs => rw [← Nat.div_add_mod n 12500, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
    simp
  have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1, h2⟩
  exact h3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma chk : (List.range 12500).filter (fun c => [206, 219, 223, 271, 291, 311, 319, 326, 343, 399, 423, 426, 466, 490, 491].contains (c % 500) &&
    (List.range 6).all (fun i => 2 ^ (c + 12500) % 1000000 / 10 ^ i % 10 % 2 != 1)) =
    [206, 219, 271, 291, 311, 319, 423, 426, 491, 706, 719, 771, 811, 826, 926, 990, 1223, 1343,
    1399, 1466, 1706, 1723, 1843, 1899, 1926, 1991, 2223, 2291, 2319, 2326, 2343, 2423, 2466, 2490,
    2491, 2706, 2719, 2771, 2791, 2811, 2819, 2923, 2926, 2991] ++
    [3206, 3219, 3271, 3311, 3326, 3426, 3490, 3723, 3843, 3899, 3966, 4206, 4223, 4343, 4399, 4426,
    4491, 4723, 4791, 4819, 4826, 4843, 4923, 4966, 4990, 4991, 5206, 5219, 5271, 5291, 5311, 5319,
    5423, 5426, 5491, 5706, 5719, 5771, 5811, 5826, 5926, 5990, 6223, 6343] ++
    [6399, 6466, 6706, 6723, 6843, 6899, 6926, 6991, 7223, 7291, 7319, 7326, 7343, 7423, 7466, 7490,
    7491, 7706, 7719, 7771, 7791, 7811, 7819, 7923, 7926, 7991, 8206, 8219, 8271, 8311, 8326, 8426,
    8490, 8723, 8843, 8899, 8966, 9206, 9223, 9343, 9399, 9426, 9491, 9723] ++
    [9791, 9819, 9826, 9843, 9923, 9966, 9990, 9991, 10206, 10219, 10271, 10291, 10311, 10319,
    10423, 10426, 10491, 10706, 10719, 10771, 10811, 10826, 10926, 10990, 11223, 11343, 11399,
    11466, 11706, 11723, 11843, 11899, 11926, 11991, 12223, 12291, 12319, 12326, 12343, 12423,
    12466, 12490, 12491] := by
  decide +kernel

lemma mod500 (n : ℕ) : n % 12500 % 500 = n % 500 := Nat.mod_mod_of_dvd n (by norm_num)

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a387907_R1.H2 := by
  intro h1 h2 h3 h4 n hn hS
  by_cases hz : ∃ i, i < 6 ∧ 2 ^ (n % 12500 + 12500) % 1000000 / 10 ^ i % 10 % 2 = 1
  · obtain ⟨i, hi, hz⟩ := hz
    have e : 2 ^ n / 10 ^ i % 10 = 2 ^ (n % 12500 + 12500) % 1000000 / 10 ^ i % 10 := by
      rw [digit_mod _ i hi, pow_mod_red n (by omega)]
    refine ⟨2 ^ n / 10 ^ i % 10, digit_mem i _ (by rw [e]; omega), ?_⟩
    rw [e, Nat.odd_iff]
    exact hz
  · have hmem : n % 12500 ∈ (List.range 12500).filter (fun c => [206, 219, 223, 271, 291, 311, 319, 326, 343, 399, 423, 426, 466, 490, 491].contains (c % 500) &&
    (List.range 6).all (fun i => 2 ^ (c + 12500) % 1000000 / 10 ^ i % 10 % 2 != 1)) := by
      rw [List.mem_filter, List.mem_range]
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      rw [Bool.and_eq_true, List.all_eq_true, mod500, List.contains_iff_mem]
      refine ⟨hS, ?_⟩
      intro i hi
      rw [List.mem_range] at hi
      simpa [bne_iff_ne] using fun h => hz ⟨i, hi, h⟩
    rw [chk] at hmem
    rcases List.mem_append.mp hmem with hmem | m4
    · rcases List.mem_append.mp hmem with hmem | m3
      · rcases List.mem_append.mp hmem with m1 | m2
        · exact h1 n hn m1
        · exact h2 n hn m2
      · exact h3 n hn m3
    · exact h4 n hn m4

end OMA.R_oeis_a387907_R1_H2_R1
