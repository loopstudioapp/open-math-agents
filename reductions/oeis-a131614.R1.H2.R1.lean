import OMAReductions.R_oeis_a131614_R1

/-!
Reduction oeis-a131614.R1.H2.R1 of step oeis-a131614.R1.H2 (`3^k` has a decimal digit `8` for every
`k > 10^9`).

The multiplicative order of `3` modulo `10^4` is `500`, so the last four decimal digits of `3^k`
depend only on `k mod 500`. A kernel computation shows that for 176 of the 500 classes these four
digits already contain a `8`, which settles those classes outright (about 35 percent of all
`k`). The 324 remaining classes are split, in increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a131614_R1_H2_R1

/-- The first 81 of the 324 classes mod 500 not settled by the last four decimal digits. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 25, 28, 30, 31, 33, 34, 35,
    36, 37, 39, 41, 42, 43, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 66, 68, 71, 72,
    73, 74, 75, 76, 77, 80, 83, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 103, 105,
    110, 111, 112, 113, 114, 115, 117, 119, 120, 121] : List ℕ) →
  8 ∈ Nat.digits 10 (3 ^ k)

/-- The second 81 of the 324 classes mod 500 not settled by the last four decimal digits. -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([122, 125, 126, 128, 130, 131, 133, 134, 135, 136, 137, 139, 141, 142, 143, 145, 146, 148, 151,
    152, 153, 155, 156, 157, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 175, 176, 177, 180,
    182, 183, 185, 186, 188, 190, 192, 193, 194, 195, 197, 199, 200, 201, 202, 205, 206, 208, 210,
    211, 212, 213, 215, 216, 217, 219, 221, 222, 225, 226, 230, 231, 233, 234, 235, 236, 237, 239,
    242, 243, 245, 246, 248] : List ℕ) →
  8 ∈ Nat.digits 10 (3 ^ k)

/-- The third 81 of the 324 classes mod 500 not settled by the last four decimal digits. -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([250, 252, 254, 256, 257, 259, 260, 261, 263, 266, 268, 271, 272, 273, 274, 275, 276, 277, 280,
    282, 283, 285, 286, 288, 290, 291, 292, 293, 294, 295, 296, 297, 300, 302, 303, 306, 308, 310,
    311, 312, 313, 314, 315, 316, 319, 320, 321, 322, 325, 326, 328, 331, 333, 334, 335, 336, 337,
    341, 342, 343, 345, 346, 348, 350, 351, 353, 354, 355, 356, 357, 359, 360, 361, 366, 368, 371,
    373, 374, 375, 376, 377] : List ℕ) →
  8 ∈ Nat.digits 10 (3 ^ k)

/-- The fourth 81 of the 324 classes mod 500 not settled by the last four decimal digits. -/
def H4 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([380, 382, 383, 385, 386, 388, 390, 391, 392, 393, 394, 395, 396, 397, 399, 401, 402, 403, 405,
    406, 408, 410, 411, 412, 414, 415, 416, 417, 419, 420, 421, 422, 425, 426, 428, 430, 431, 433,
    435, 436, 437, 439, 441, 442, 443, 445, 446, 448, 450, 451, 452, 453, 454, 455, 456, 459, 460,
    461, 463, 466, 468, 471, 472, 473, 474, 475, 476, 477, 480, 482, 483, 485, 486, 490, 491, 492,
    493, 494, 496, 497, 499] : List ℕ) →
  8 ∈ Nat.digits 10 (3 ^ k)

lemma digit_eq (i : ℕ) : ∀ x : ℕ, x / 10 ^ i % 10 = 8 → 8 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at h
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at h
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

lemma digit_mod (x i : ℕ) (hi : i < 4) : x / 10 ^ i % 10 = x % 10000 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10000 := by
    rw [← pow_succ, show (10000 : ℕ) = 10 ^ 4 by norm_num]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10000),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 3 ^ 500 % 10000 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) : 3 ^ n % 10000 = 3 ^ (n % 500) % 10000 := by
  conv_lhs => rw [← Nat.div_add_mod n 500, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
  simp

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    (List.range 4).all (fun i => 3 ^ c % 10000 / 10 ^ i % 10 != 8)) =
    [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 25, 28, 30, 31, 33, 34, 35,
    36, 37, 39, 41, 42, 43, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 66, 68, 71, 72,
    73, 74, 75, 76, 77, 80, 83, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 103, 105,
    110, 111, 112, 113, 114, 115, 117, 119, 120, 121] ++
    [122, 125, 126, 128, 130, 131, 133, 134, 135, 136, 137, 139, 141, 142, 143, 145, 146, 148, 151,
    152, 153, 155, 156, 157, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 175, 176, 177, 180,
    182, 183, 185, 186, 188, 190, 192, 193, 194, 195, 197, 199, 200, 201, 202, 205, 206, 208, 210,
    211, 212, 213, 215, 216, 217, 219, 221, 222, 225, 226, 230, 231, 233, 234, 235, 236, 237, 239,
    242, 243, 245, 246, 248] ++
    [250, 252, 254, 256, 257, 259, 260, 261, 263, 266, 268, 271, 272, 273, 274, 275, 276, 277, 280,
    282, 283, 285, 286, 288, 290, 291, 292, 293, 294, 295, 296, 297, 300, 302, 303, 306, 308, 310,
    311, 312, 313, 314, 315, 316, 319, 320, 321, 322, 325, 326, 328, 331, 333, 334, 335, 336, 337,
    341, 342, 343, 345, 346, 348, 350, 351, 353, 354, 355, 356, 357, 359, 360, 361, 366, 368, 371,
    373, 374, 375, 376, 377] ++
    [380, 382, 383, 385, 386, 388, 390, 391, 392, 393, 394, 395, 396, 397, 399, 401, 402, 403, 405,
    406, 408, 410, 411, 412, 414, 415, 416, 417, 419, 420, 421, 422, 425, 426, 428, 430, 431, 433,
    435, 436, 437, 439, 441, 442, 443, 445, 446, 448, 450, 451, 452, 453, 454, 455, 456, 459, 460,
    461, 463, 466, 468, 471, 472, 473, 474, 475, 476, 477, 480, 482, 483, 485, 486, 490, 491, 492,
    493, 494, 496, 497, 499] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a131614_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  by_cases hz : ∃ i, i < 4 ∧ 3 ^ (k % 500) % 10000 / 10 ^ i % 10 = 8
  · obtain ⟨i, hi, hz⟩ := hz
    apply digit_eq i (3 ^ k)
    rw [digit_mod _ i hi, pow_mod_red]
    exact hz
  · have hmem : k % 500 ∈ (List.range 500).filter (fun c =>
    (List.range 4).all (fun i => 3 ^ c % 10000 / 10 ^ i % 10 != 8)) := by
      rw [List.mem_filter, List.mem_range]
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      simpa [bne_iff_ne] using fun h => hz ⟨i, hi, h⟩
    rw [chk] at hmem
    rcases List.mem_append.mp hmem with hmem | m4
    · rcases List.mem_append.mp hmem with hmem | m3
      · rcases List.mem_append.mp hmem with m1 | m2
        · exact h1 k hk m1
        · exact h2 k hk m2
      · exact h3 k hk m3
    · exact h4 k hk m4

end OMA.R_oeis_a131614_R1_H2_R1
