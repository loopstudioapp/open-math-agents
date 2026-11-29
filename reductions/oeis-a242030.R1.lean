import OMAStatements.S_oeis_a242030

/-!
Reduction oeis-a242030.R1 (the map x -> x/2 + 1 for even x, 3x - 1 for odd x).

Every orbit from x >= 3 stays >= 3, and 8 lies on the cycle 8 -> 5 -> 14 -> 8.  The starts
3, 4 and 5 reach 8 directly, so by strong induction it suffices that every orbit from y >= 6
drops below its start.  This descent is proved here for every even y and, by uniform chains
of at most 11 steps, for 51 of the 64 odd classes mod 128.  The remaining 13 odd classes
are grouped into H1 to H4.
-/

namespace OMA.R_oeis_a242030_R1

open OMA.S_oeis_a242030

/-- Descent for the classes with y = 3 (mod 16) not settled here. -/
def H1 : Prop := ∀ y : ℕ, 6 ≤ y → (y % 128 = 19 ∨ y % 128 = 83 ∨ y % 128 = 115) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with y = 7 (mod 16) not settled here. -/
def H2 : Prop := ∀ y : ℕ, 6 ≤ y → (y % 128 = 55 ∨ y % 128 = 87 ∨ y % 128 = 119) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with y = 15 (mod 32) not settled here. -/
def H3 : Prop := ∀ y : ℕ, 6 ≤ y → (y % 128 = 15 ∨ y % 128 = 79 ∨ y % 128 = 111) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with y = 31 (mod 32) not settled here. -/
def H4 : Prop := ∀ y : ℕ, 6 ≤ y → (y % 128 = 31 ∨ y % 128 = 63 ∨ y % 128 = 95 ∨ y % 128 = 127) →
  ∃ k : ℕ, (f^[k]) y < y

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ v = y / 2 + 1) ∨ (y % 2 = 1 ∧ v = 3 * y - 1)) :
    f y = v := by
  unfold f
  split_ifs <;> omega

lemma f_ge (y : ℕ) (hy : 3 ≤ y) : 3 ≤ f y := by
  unfold f
  split_ifs <;> omega

lemma iter_ge (k y : ℕ) (hy : 3 ≤ y) : 3 ≤ (f^[k]) y := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact f_ge _ ih

lemma desc_even (y : ℕ) (h : y % 2 = 0) (hy : 6 ≤ y) : ∃ k : ℕ, (f^[k]) y < y :=
  ⟨1, by rw [show (f^[1]) y = f y from rfl, s_val y (y / 2 + 1) (by omega)]; omega⟩

lemma desc_1 (t : ℕ) (hy : 6 ≤ 128 * t + 1) :
    ∃ k : ℕ, (f^[k]) (128 * t + 1) < 128 * t + 1 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 1) (384 * t + 2) (by omega),
    s_val (384 * t + 2) (192 * t + 2) (by omega),
    s_val (192 * t + 2) (96 * t + 2) (by omega)]
  omega

lemma desc_3 (t : ℕ) (hy : 6 ≤ 128 * t + 3) :
    ∃ k : ℕ, (f^[k]) (128 * t + 3) < 128 * t + 3 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 3) (384 * t + 8) (by omega),
    s_val (384 * t + 8) (192 * t + 5) (by omega),
    s_val (192 * t + 5) (576 * t + 14) (by omega),
    s_val (576 * t + 14) (288 * t + 8) (by omega),
    s_val (288 * t + 8) (144 * t + 5) (by omega),
    s_val (144 * t + 5) (432 * t + 14) (by omega),
    s_val (432 * t + 14) (216 * t + 8) (by omega),
    s_val (216 * t + 8) (108 * t + 5) (by omega)]
  omega

lemma desc_5 (t : ℕ) (hy : 6 ≤ 128 * t + 5) :
    ∃ k : ℕ, (f^[k]) (128 * t + 5) < 128 * t + 5 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 5) (384 * t + 14) (by omega),
    s_val (384 * t + 14) (192 * t + 8) (by omega),
    s_val (192 * t + 8) (96 * t + 5) (by omega)]
  omega

lemma desc_7 (t : ℕ) (hy : 6 ≤ 128 * t + 7) :
    ∃ k : ℕ, (f^[k]) (128 * t + 7) < 128 * t + 7 := by
  refine ⟨9, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 7) (384 * t + 20) (by omega),
    s_val (384 * t + 20) (192 * t + 11) (by omega),
    s_val (192 * t + 11) (576 * t + 32) (by omega),
    s_val (576 * t + 32) (288 * t + 17) (by omega),
    s_val (288 * t + 17) (864 * t + 50) (by omega),
    s_val (864 * t + 50) (432 * t + 26) (by omega),
    s_val (432 * t + 26) (216 * t + 14) (by omega),
    s_val (216 * t + 14) (108 * t + 8) (by omega),
    s_val (108 * t + 8) (54 * t + 5) (by omega)]
  omega

lemma desc_9 (t : ℕ) (hy : 6 ≤ 128 * t + 9) :
    ∃ k : ℕ, (f^[k]) (128 * t + 9) < 128 * t + 9 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 9) (384 * t + 26) (by omega),
    s_val (384 * t + 26) (192 * t + 14) (by omega),
    s_val (192 * t + 14) (96 * t + 8) (by omega)]
  omega

lemma desc_11 (t : ℕ) (hy : 6 ≤ 128 * t + 11) :
    ∃ k : ℕ, (f^[k]) (128 * t + 11) < 128 * t + 11 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 11) (384 * t + 32) (by omega),
    s_val (384 * t + 32) (192 * t + 17) (by omega),
    s_val (192 * t + 17) (576 * t + 50) (by omega),
    s_val (576 * t + 50) (288 * t + 26) (by omega),
    s_val (288 * t + 26) (144 * t + 14) (by omega),
    s_val (144 * t + 14) (72 * t + 8) (by omega)]
  omega

lemma desc_13 (t : ℕ) (hy : 6 ≤ 128 * t + 13) :
    ∃ k : ℕ, (f^[k]) (128 * t + 13) < 128 * t + 13 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 13) (384 * t + 38) (by omega),
    s_val (384 * t + 38) (192 * t + 20) (by omega),
    s_val (192 * t + 20) (96 * t + 11) (by omega)]
  omega

lemma desc_17 (t : ℕ) (hy : 6 ≤ 128 * t + 17) :
    ∃ k : ℕ, (f^[k]) (128 * t + 17) < 128 * t + 17 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 17) (384 * t + 50) (by omega),
    s_val (384 * t + 50) (192 * t + 26) (by omega),
    s_val (192 * t + 26) (96 * t + 14) (by omega)]
  omega

lemma desc_21 (t : ℕ) (hy : 6 ≤ 128 * t + 21) :
    ∃ k : ℕ, (f^[k]) (128 * t + 21) < 128 * t + 21 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 21) (384 * t + 62) (by omega),
    s_val (384 * t + 62) (192 * t + 32) (by omega),
    s_val (192 * t + 32) (96 * t + 17) (by omega)]
  omega

lemma desc_23 (t : ℕ) (hy : 6 ≤ 128 * t + 23) :
    ∃ k : ℕ, (f^[k]) (128 * t + 23) < 128 * t + 23 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 23) (384 * t + 68) (by omega),
    s_val (384 * t + 68) (192 * t + 35) (by omega),
    s_val (192 * t + 35) (576 * t + 104) (by omega),
    s_val (576 * t + 104) (288 * t + 53) (by omega),
    s_val (288 * t + 53) (864 * t + 158) (by omega),
    s_val (864 * t + 158) (432 * t + 80) (by omega),
    s_val (432 * t + 80) (216 * t + 41) (by omega),
    s_val (216 * t + 41) (648 * t + 122) (by omega),
    s_val (648 * t + 122) (324 * t + 62) (by omega),
    s_val (324 * t + 62) (162 * t + 32) (by omega),
    s_val (162 * t + 32) (81 * t + 17) (by omega)]
  omega

lemma desc_25 (t : ℕ) (hy : 6 ≤ 128 * t + 25) :
    ∃ k : ℕ, (f^[k]) (128 * t + 25) < 128 * t + 25 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 25) (384 * t + 74) (by omega),
    s_val (384 * t + 74) (192 * t + 38) (by omega),
    s_val (192 * t + 38) (96 * t + 20) (by omega)]
  omega

lemma desc_27 (t : ℕ) (hy : 6 ≤ 128 * t + 27) :
    ∃ k : ℕ, (f^[k]) (128 * t + 27) < 128 * t + 27 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 27) (384 * t + 80) (by omega),
    s_val (384 * t + 80) (192 * t + 41) (by omega),
    s_val (192 * t + 41) (576 * t + 122) (by omega),
    s_val (576 * t + 122) (288 * t + 62) (by omega),
    s_val (288 * t + 62) (144 * t + 32) (by omega),
    s_val (144 * t + 32) (72 * t + 17) (by omega)]
  omega

lemma desc_29 (t : ℕ) (hy : 6 ≤ 128 * t + 29) :
    ∃ k : ℕ, (f^[k]) (128 * t + 29) < 128 * t + 29 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 29) (384 * t + 86) (by omega),
    s_val (384 * t + 86) (192 * t + 44) (by omega),
    s_val (192 * t + 44) (96 * t + 23) (by omega)]
  omega

lemma desc_33 (t : ℕ) (hy : 6 ≤ 128 * t + 33) :
    ∃ k : ℕ, (f^[k]) (128 * t + 33) < 128 * t + 33 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 33) (384 * t + 98) (by omega),
    s_val (384 * t + 98) (192 * t + 50) (by omega),
    s_val (192 * t + 50) (96 * t + 26) (by omega)]
  omega

lemma desc_35 (t : ℕ) (hy : 6 ≤ 128 * t + 35) :
    ∃ k : ℕ, (f^[k]) (128 * t + 35) < 128 * t + 35 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 35) (384 * t + 104) (by omega),
    s_val (384 * t + 104) (192 * t + 53) (by omega),
    s_val (192 * t + 53) (576 * t + 158) (by omega),
    s_val (576 * t + 158) (288 * t + 80) (by omega),
    s_val (288 * t + 80) (144 * t + 41) (by omega),
    s_val (144 * t + 41) (432 * t + 122) (by omega),
    s_val (432 * t + 122) (216 * t + 62) (by omega),
    s_val (216 * t + 62) (108 * t + 32) (by omega)]
  omega

lemma desc_37 (t : ℕ) (hy : 6 ≤ 128 * t + 37) :
    ∃ k : ℕ, (f^[k]) (128 * t + 37) < 128 * t + 37 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 37) (384 * t + 110) (by omega),
    s_val (384 * t + 110) (192 * t + 56) (by omega),
    s_val (192 * t + 56) (96 * t + 29) (by omega)]
  omega

lemma desc_39 (t : ℕ) (hy : 6 ≤ 128 * t + 39) :
    ∃ k : ℕ, (f^[k]) (128 * t + 39) < 128 * t + 39 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 39) (384 * t + 116) (by omega),
    s_val (384 * t + 116) (192 * t + 59) (by omega),
    s_val (192 * t + 59) (576 * t + 176) (by omega),
    s_val (576 * t + 176) (288 * t + 89) (by omega),
    s_val (288 * t + 89) (864 * t + 266) (by omega),
    s_val (864 * t + 266) (432 * t + 134) (by omega),
    s_val (432 * t + 134) (216 * t + 68) (by omega),
    s_val (216 * t + 68) (108 * t + 35) (by omega)]
  omega

lemma desc_41 (t : ℕ) (hy : 6 ≤ 128 * t + 41) :
    ∃ k : ℕ, (f^[k]) (128 * t + 41) < 128 * t + 41 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 41) (384 * t + 122) (by omega),
    s_val (384 * t + 122) (192 * t + 62) (by omega),
    s_val (192 * t + 62) (96 * t + 32) (by omega)]
  omega

lemma desc_43 (t : ℕ) (hy : 6 ≤ 128 * t + 43) :
    ∃ k : ℕ, (f^[k]) (128 * t + 43) < 128 * t + 43 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 43) (384 * t + 128) (by omega),
    s_val (384 * t + 128) (192 * t + 65) (by omega),
    s_val (192 * t + 65) (576 * t + 194) (by omega),
    s_val (576 * t + 194) (288 * t + 98) (by omega),
    s_val (288 * t + 98) (144 * t + 50) (by omega),
    s_val (144 * t + 50) (72 * t + 26) (by omega)]
  omega

lemma desc_45 (t : ℕ) (hy : 6 ≤ 128 * t + 45) :
    ∃ k : ℕ, (f^[k]) (128 * t + 45) < 128 * t + 45 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 45) (384 * t + 134) (by omega),
    s_val (384 * t + 134) (192 * t + 68) (by omega),
    s_val (192 * t + 68) (96 * t + 35) (by omega)]
  omega

lemma desc_47 (t : ℕ) (hy : 6 ≤ 128 * t + 47) :
    ∃ k : ℕ, (f^[k]) (128 * t + 47) < 128 * t + 47 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 47) (384 * t + 140) (by omega),
    s_val (384 * t + 140) (192 * t + 71) (by omega),
    s_val (192 * t + 71) (576 * t + 212) (by omega),
    s_val (576 * t + 212) (288 * t + 107) (by omega),
    s_val (288 * t + 107) (864 * t + 320) (by omega),
    s_val (864 * t + 320) (432 * t + 161) (by omega),
    s_val (432 * t + 161) (1296 * t + 482) (by omega),
    s_val (1296 * t + 482) (648 * t + 242) (by omega),
    s_val (648 * t + 242) (324 * t + 122) (by omega),
    s_val (324 * t + 122) (162 * t + 62) (by omega),
    s_val (162 * t + 62) (81 * t + 32) (by omega)]
  omega

lemma desc_49 (t : ℕ) (hy : 6 ≤ 128 * t + 49) :
    ∃ k : ℕ, (f^[k]) (128 * t + 49) < 128 * t + 49 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 49) (384 * t + 146) (by omega),
    s_val (384 * t + 146) (192 * t + 74) (by omega),
    s_val (192 * t + 74) (96 * t + 38) (by omega)]
  omega

lemma desc_51 (t : ℕ) (hy : 6 ≤ 128 * t + 51) :
    ∃ k : ℕ, (f^[k]) (128 * t + 51) < 128 * t + 51 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 51) (384 * t + 152) (by omega),
    s_val (384 * t + 152) (192 * t + 77) (by omega),
    s_val (192 * t + 77) (576 * t + 230) (by omega),
    s_val (576 * t + 230) (288 * t + 116) (by omega),
    s_val (288 * t + 116) (144 * t + 59) (by omega),
    s_val (144 * t + 59) (432 * t + 176) (by omega),
    s_val (432 * t + 176) (216 * t + 89) (by omega),
    s_val (216 * t + 89) (648 * t + 266) (by omega),
    s_val (648 * t + 266) (324 * t + 134) (by omega),
    s_val (324 * t + 134) (162 * t + 68) (by omega),
    s_val (162 * t + 68) (81 * t + 35) (by omega)]
  omega

lemma desc_53 (t : ℕ) (hy : 6 ≤ 128 * t + 53) :
    ∃ k : ℕ, (f^[k]) (128 * t + 53) < 128 * t + 53 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 53) (384 * t + 158) (by omega),
    s_val (384 * t + 158) (192 * t + 80) (by omega),
    s_val (192 * t + 80) (96 * t + 41) (by omega)]
  omega

lemma desc_57 (t : ℕ) (hy : 6 ≤ 128 * t + 57) :
    ∃ k : ℕ, (f^[k]) (128 * t + 57) < 128 * t + 57 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 57) (384 * t + 170) (by omega),
    s_val (384 * t + 170) (192 * t + 86) (by omega),
    s_val (192 * t + 86) (96 * t + 44) (by omega)]
  omega

lemma desc_59 (t : ℕ) (hy : 6 ≤ 128 * t + 59) :
    ∃ k : ℕ, (f^[k]) (128 * t + 59) < 128 * t + 59 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 59) (384 * t + 176) (by omega),
    s_val (384 * t + 176) (192 * t + 89) (by omega),
    s_val (192 * t + 89) (576 * t + 266) (by omega),
    s_val (576 * t + 266) (288 * t + 134) (by omega),
    s_val (288 * t + 134) (144 * t + 68) (by omega),
    s_val (144 * t + 68) (72 * t + 35) (by omega)]
  omega

lemma desc_61 (t : ℕ) (hy : 6 ≤ 128 * t + 61) :
    ∃ k : ℕ, (f^[k]) (128 * t + 61) < 128 * t + 61 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 61) (384 * t + 182) (by omega),
    s_val (384 * t + 182) (192 * t + 92) (by omega),
    s_val (192 * t + 92) (96 * t + 47) (by omega)]
  omega

lemma desc_65 (t : ℕ) (hy : 6 ≤ 128 * t + 65) :
    ∃ k : ℕ, (f^[k]) (128 * t + 65) < 128 * t + 65 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 65) (384 * t + 194) (by omega),
    s_val (384 * t + 194) (192 * t + 98) (by omega),
    s_val (192 * t + 98) (96 * t + 50) (by omega)]
  omega

lemma desc_67 (t : ℕ) (hy : 6 ≤ 128 * t + 67) :
    ∃ k : ℕ, (f^[k]) (128 * t + 67) < 128 * t + 67 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 67) (384 * t + 200) (by omega),
    s_val (384 * t + 200) (192 * t + 101) (by omega),
    s_val (192 * t + 101) (576 * t + 302) (by omega),
    s_val (576 * t + 302) (288 * t + 152) (by omega),
    s_val (288 * t + 152) (144 * t + 77) (by omega),
    s_val (144 * t + 77) (432 * t + 230) (by omega),
    s_val (432 * t + 230) (216 * t + 116) (by omega),
    s_val (216 * t + 116) (108 * t + 59) (by omega)]
  omega

lemma desc_69 (t : ℕ) (hy : 6 ≤ 128 * t + 69) :
    ∃ k : ℕ, (f^[k]) (128 * t + 69) < 128 * t + 69 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 69) (384 * t + 206) (by omega),
    s_val (384 * t + 206) (192 * t + 104) (by omega),
    s_val (192 * t + 104) (96 * t + 53) (by omega)]
  omega

lemma desc_71 (t : ℕ) (hy : 6 ≤ 128 * t + 71) :
    ∃ k : ℕ, (f^[k]) (128 * t + 71) < 128 * t + 71 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 71) (384 * t + 212) (by omega),
    s_val (384 * t + 212) (192 * t + 107) (by omega),
    s_val (192 * t + 107) (576 * t + 320) (by omega),
    s_val (576 * t + 320) (288 * t + 161) (by omega),
    s_val (288 * t + 161) (864 * t + 482) (by omega),
    s_val (864 * t + 482) (432 * t + 242) (by omega),
    s_val (432 * t + 242) (216 * t + 122) (by omega),
    s_val (216 * t + 122) (108 * t + 62) (by omega)]
  omega

lemma desc_73 (t : ℕ) (hy : 6 ≤ 128 * t + 73) :
    ∃ k : ℕ, (f^[k]) (128 * t + 73) < 128 * t + 73 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 73) (384 * t + 218) (by omega),
    s_val (384 * t + 218) (192 * t + 110) (by omega),
    s_val (192 * t + 110) (96 * t + 56) (by omega)]
  omega

lemma desc_75 (t : ℕ) (hy : 6 ≤ 128 * t + 75) :
    ∃ k : ℕ, (f^[k]) (128 * t + 75) < 128 * t + 75 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 75) (384 * t + 224) (by omega),
    s_val (384 * t + 224) (192 * t + 113) (by omega),
    s_val (192 * t + 113) (576 * t + 338) (by omega),
    s_val (576 * t + 338) (288 * t + 170) (by omega),
    s_val (288 * t + 170) (144 * t + 86) (by omega),
    s_val (144 * t + 86) (72 * t + 44) (by omega)]
  omega

lemma desc_77 (t : ℕ) (hy : 6 ≤ 128 * t + 77) :
    ∃ k : ℕ, (f^[k]) (128 * t + 77) < 128 * t + 77 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 77) (384 * t + 230) (by omega),
    s_val (384 * t + 230) (192 * t + 116) (by omega),
    s_val (192 * t + 116) (96 * t + 59) (by omega)]
  omega

lemma desc_81 (t : ℕ) (hy : 6 ≤ 128 * t + 81) :
    ∃ k : ℕ, (f^[k]) (128 * t + 81) < 128 * t + 81 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 81) (384 * t + 242) (by omega),
    s_val (384 * t + 242) (192 * t + 122) (by omega),
    s_val (192 * t + 122) (96 * t + 62) (by omega)]
  omega

lemma desc_85 (t : ℕ) (hy : 6 ≤ 128 * t + 85) :
    ∃ k : ℕ, (f^[k]) (128 * t + 85) < 128 * t + 85 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 85) (384 * t + 254) (by omega),
    s_val (384 * t + 254) (192 * t + 128) (by omega),
    s_val (192 * t + 128) (96 * t + 65) (by omega)]
  omega

lemma desc_89 (t : ℕ) (hy : 6 ≤ 128 * t + 89) :
    ∃ k : ℕ, (f^[k]) (128 * t + 89) < 128 * t + 89 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 89) (384 * t + 266) (by omega),
    s_val (384 * t + 266) (192 * t + 134) (by omega),
    s_val (192 * t + 134) (96 * t + 68) (by omega)]
  omega

lemma desc_91 (t : ℕ) (hy : 6 ≤ 128 * t + 91) :
    ∃ k : ℕ, (f^[k]) (128 * t + 91) < 128 * t + 91 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 91) (384 * t + 272) (by omega),
    s_val (384 * t + 272) (192 * t + 137) (by omega),
    s_val (192 * t + 137) (576 * t + 410) (by omega),
    s_val (576 * t + 410) (288 * t + 206) (by omega),
    s_val (288 * t + 206) (144 * t + 104) (by omega),
    s_val (144 * t + 104) (72 * t + 53) (by omega)]
  omega

lemma desc_93 (t : ℕ) (hy : 6 ≤ 128 * t + 93) :
    ∃ k : ℕ, (f^[k]) (128 * t + 93) < 128 * t + 93 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 93) (384 * t + 278) (by omega),
    s_val (384 * t + 278) (192 * t + 140) (by omega),
    s_val (192 * t + 140) (96 * t + 71) (by omega)]
  omega

lemma desc_97 (t : ℕ) (hy : 6 ≤ 128 * t + 97) :
    ∃ k : ℕ, (f^[k]) (128 * t + 97) < 128 * t + 97 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 97) (384 * t + 290) (by omega),
    s_val (384 * t + 290) (192 * t + 146) (by omega),
    s_val (192 * t + 146) (96 * t + 74) (by omega)]
  omega

lemma desc_99 (t : ℕ) (hy : 6 ≤ 128 * t + 99) :
    ∃ k : ℕ, (f^[k]) (128 * t + 99) < 128 * t + 99 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 99) (384 * t + 296) (by omega),
    s_val (384 * t + 296) (192 * t + 149) (by omega),
    s_val (192 * t + 149) (576 * t + 446) (by omega),
    s_val (576 * t + 446) (288 * t + 224) (by omega),
    s_val (288 * t + 224) (144 * t + 113) (by omega),
    s_val (144 * t + 113) (432 * t + 338) (by omega),
    s_val (432 * t + 338) (216 * t + 170) (by omega),
    s_val (216 * t + 170) (108 * t + 86) (by omega)]
  omega

lemma desc_101 (t : ℕ) (hy : 6 ≤ 128 * t + 101) :
    ∃ k : ℕ, (f^[k]) (128 * t + 101) < 128 * t + 101 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 101) (384 * t + 302) (by omega),
    s_val (384 * t + 302) (192 * t + 152) (by omega),
    s_val (192 * t + 152) (96 * t + 77) (by omega)]
  omega

lemma desc_103 (t : ℕ) (hy : 6 ≤ 128 * t + 103) :
    ∃ k : ℕ, (f^[k]) (128 * t + 103) < 128 * t + 103 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 103) (384 * t + 308) (by omega),
    s_val (384 * t + 308) (192 * t + 155) (by omega),
    s_val (192 * t + 155) (576 * t + 464) (by omega),
    s_val (576 * t + 464) (288 * t + 233) (by omega),
    s_val (288 * t + 233) (864 * t + 698) (by omega),
    s_val (864 * t + 698) (432 * t + 350) (by omega),
    s_val (432 * t + 350) (216 * t + 176) (by omega),
    s_val (216 * t + 176) (108 * t + 89) (by omega)]
  omega

lemma desc_105 (t : ℕ) (hy : 6 ≤ 128 * t + 105) :
    ∃ k : ℕ, (f^[k]) (128 * t + 105) < 128 * t + 105 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 105) (384 * t + 314) (by omega),
    s_val (384 * t + 314) (192 * t + 158) (by omega),
    s_val (192 * t + 158) (96 * t + 80) (by omega)]
  omega

lemma desc_107 (t : ℕ) (hy : 6 ≤ 128 * t + 107) :
    ∃ k : ℕ, (f^[k]) (128 * t + 107) < 128 * t + 107 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 107) (384 * t + 320) (by omega),
    s_val (384 * t + 320) (192 * t + 161) (by omega),
    s_val (192 * t + 161) (576 * t + 482) (by omega),
    s_val (576 * t + 482) (288 * t + 242) (by omega),
    s_val (288 * t + 242) (144 * t + 122) (by omega),
    s_val (144 * t + 122) (72 * t + 62) (by omega)]
  omega

lemma desc_109 (t : ℕ) (hy : 6 ≤ 128 * t + 109) :
    ∃ k : ℕ, (f^[k]) (128 * t + 109) < 128 * t + 109 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 109) (384 * t + 326) (by omega),
    s_val (384 * t + 326) (192 * t + 164) (by omega),
    s_val (192 * t + 164) (96 * t + 83) (by omega)]
  omega

lemma desc_113 (t : ℕ) (hy : 6 ≤ 128 * t + 113) :
    ∃ k : ℕ, (f^[k]) (128 * t + 113) < 128 * t + 113 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 113) (384 * t + 338) (by omega),
    s_val (384 * t + 338) (192 * t + 170) (by omega),
    s_val (192 * t + 170) (96 * t + 86) (by omega)]
  omega

lemma desc_117 (t : ℕ) (hy : 6 ≤ 128 * t + 117) :
    ∃ k : ℕ, (f^[k]) (128 * t + 117) < 128 * t + 117 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 117) (384 * t + 350) (by omega),
    s_val (384 * t + 350) (192 * t + 176) (by omega),
    s_val (192 * t + 176) (96 * t + 89) (by omega)]
  omega

lemma desc_121 (t : ℕ) (hy : 6 ≤ 128 * t + 121) :
    ∃ k : ℕ, (f^[k]) (128 * t + 121) < 128 * t + 121 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 121) (384 * t + 362) (by omega),
    s_val (384 * t + 362) (192 * t + 182) (by omega),
    s_val (192 * t + 182) (96 * t + 92) (by omega)]
  omega

lemma desc_123 (t : ℕ) (hy : 6 ≤ 128 * t + 123) :
    ∃ k : ℕ, (f^[k]) (128 * t + 123) < 128 * t + 123 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 123) (384 * t + 368) (by omega),
    s_val (384 * t + 368) (192 * t + 185) (by omega),
    s_val (192 * t + 185) (576 * t + 554) (by omega),
    s_val (576 * t + 554) (288 * t + 278) (by omega),
    s_val (288 * t + 278) (144 * t + 140) (by omega),
    s_val (144 * t + 140) (72 * t + 71) (by omega)]
  omega

lemma desc_125 (t : ℕ) (hy : 6 ≤ 128 * t + 125) :
    ∃ k : ℕ, (f^[k]) (128 * t + 125) < 128 * t + 125 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (128 * t + 125) (384 * t + 374) (by omega),
    s_val (384 * t + 374) (192 * t + 188) (by omega),
    s_val (192 * t + 188) (96 * t + 95) (by omega)]
  omega

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (y : ℕ) (hy : 6 ≤ y) :
    ∃ k : ℕ, (f^[k]) y < y := by
  by_cases h0 : y % 2 = 0
  · exact desc_even y h0 hy
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 128 ∧ y = 128 * t + r :=
    ⟨y / 128, y % 128, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 128).symm⟩
  interval_cases r
  · omega
  · exact desc_1 t hy
  · omega
  · exact desc_3 t hy
  · omega
  · exact desc_5 t hy
  · omega
  · exact desc_7 t hy
  · omega
  · exact desc_9 t hy
  · omega
  · exact desc_11 t hy
  · omega
  · exact desc_13 t hy
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · exact desc_17 t hy
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · exact desc_21 t hy
  · omega
  · exact desc_23 t hy
  · omega
  · exact desc_25 t hy
  · omega
  · exact desc_27 t hy
  · omega
  · exact desc_29 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_33 t hy
  · omega
  · exact desc_35 t hy
  · omega
  · exact desc_37 t hy
  · omega
  · exact desc_39 t hy
  · omega
  · exact desc_41 t hy
  · omega
  · exact desc_43 t hy
  · omega
  · exact desc_45 t hy
  · omega
  · exact desc_47 t hy
  · omega
  · exact desc_49 t hy
  · omega
  · exact desc_51 t hy
  · omega
  · exact desc_53 t hy
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · exact desc_57 t hy
  · omega
  · exact desc_59 t hy
  · omega
  · exact desc_61 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_65 t hy
  · omega
  · exact desc_67 t hy
  · omega
  · exact desc_69 t hy
  · omega
  · exact desc_71 t hy
  · omega
  · exact desc_73 t hy
  · omega
  · exact desc_75 t hy
  · omega
  · exact desc_77 t hy
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · exact desc_81 t hy
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · exact desc_85 t hy
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · exact desc_89 t hy
  · omega
  · exact desc_91 t hy
  · omega
  · exact desc_93 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_97 t hy
  · omega
  · exact desc_99 t hy
  · omega
  · exact desc_101 t hy
  · omega
  · exact desc_103 t hy
  · omega
  · exact desc_105 t hy
  · omega
  · exact desc_107 t hy
  · omega
  · exact desc_109 t hy
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · exact desc_113 t hy
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · exact desc_117 t hy
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · exact desc_121 t hy
  · omega
  · exact desc_123 t hy
  · omega
  · exact desc_125 t hy
  · omega
  · exact h4 _ hy (by omega)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a242030.main := by
  intro h1 h2 h3 h4
  have key : ∀ y : ℕ, 3 ≤ y → ∃ j, (f^[j]) y = 8 := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy
      rcases Nat.lt_or_ge y 6 with hl | hl
      · interval_cases y
        · exact ⟨1, by rw [show (f^[1]) 3 = f 3 from rfl, s_val 3 8 (by omega)]⟩
        · exact ⟨2, by rw [show (f^[2]) 4 = f (f 4) from rfl, s_val 4 3 (by omega),
            s_val 3 8 (by omega)]⟩
        · exact ⟨2, by rw [show (f^[2]) 5 = f (f 5) from rfl, s_val 5 14 (by omega),
            s_val 14 8 (by omega)]⟩
      · obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 y hl
        obtain ⟨j, hj⟩ := ih _ hk (iter_ge k y hy)
        exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
  intro x hx
  exact key x hx

end OMA.R_oeis_a242030_R1

