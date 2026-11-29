import OMAStatements.S_oeis_a350034

/-!
Reduction oeis-a350034.R1 (the 5x+1 map with division by gcd(n, 6)).

Every orbit from y >= 1 stays >= 1, so by strong induction it suffices that every orbit from a
start y >= 2 drops below its start. If gcd(y, 6) > 1 one step divides y. If y = 1 (mod 6) the
orbit goes 5y+1 = 0 (mod 6) and then (5y+1)/6 < y. For y = 5 (mod 6), uniform chains of at
most nine steps settle 31 of the 48 such classes mod 288. The remaining 17 classes are split
into H1 to H4.

Credit: @loopstudioapp
-/

namespace OMA.R_oeis_a350034_R1

open OMA.S_oeis_a350034

/-- Descent for the classes 5, 95, 149, 221, 287 (mod 288). -/
def H1 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 288 = 5 ∨ y % 288 = 95 ∨ y % 288 = 149 ∨ y % 288 = 221 ∨ y % 288 = 287) →
  ∃ k : ℕ, a^[k] y < y

/-- Descent for the classes 23, 101, 167, 245 (mod 288). -/
def H2 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 288 = 23 ∨ y % 288 = 101 ∨ y % 288 = 167 ∨ y % 288 = 245) →
  ∃ k : ℕ, a^[k] y < y

/-- Descent for the classes 29, 119, 173, 263 (mod 288). -/
def H3 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 288 = 29 ∨ y % 288 = 119 ∨ y % 288 = 173 ∨ y % 288 = 263) →
  ∃ k : ℕ, a^[k] y < y

/-- Descent for the classes 77, 137, 191, 281 (mod 288). -/
def H4 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 288 = 77 ∨ y % 288 = 137 ∨ y % 288 = 191 ∨ y % 288 = 281) →
  ∃ k : ℕ, a^[k] y < y

lemma gcd6 (y : ℕ) : Nat.gcd y 6 = Nat.gcd (y % 6) 6 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]

lemma s_val (y v : ℕ) (h : (y % 6 = 0 ∧ 6 * v = y) ∨ ((y % 6 = 2 ∨ y % 6 = 4) ∧ 2 * v = y) ∨
    (y % 6 = 3 ∧ 3 * v = y) ∨ ((y % 6 = 1 ∨ y % 6 = 5) ∧ v = 5 * y + 1)) : a y = v := by
  unfold a
  rw [gcd6]
  rcases h with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> rw [h1] <;> norm_num <;> omega

lemma a_pos (y : ℕ) (hy : 1 ≤ y) : 1 ≤ a y := by
  unfold a
  split_ifs
  · exact Nat.div_pos (Nat.gcd_le_left 6 (by omega)) (Nat.gcd_pos_of_pos_left 6 (by omega))
  · omega

lemma iter_pos (k y : ℕ) (hy : 1 ≤ y) : 1 ≤ a^[k] y := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact a_pos _ ih

lemma desc_11 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 11) < 288 * t + 11 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 11) (1440 * t + 56) (by omega),
    s_val (1440 * t + 56) (720 * t + 28) (by omega),
    s_val (720 * t + 28) (360 * t + 14) (by omega),
    s_val (360 * t + 14) (180 * t + 7) (by omega)]
  omega

lemma desc_17 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 17) < 288 * t + 17 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 17) (1440 * t + 86) (by omega),
    s_val (1440 * t + 86) (720 * t + 43) (by omega),
    s_val (720 * t + 43) (3600 * t + 216) (by omega),
    s_val (3600 * t + 216) (600 * t + 36) (by omega),
    s_val (600 * t + 36) (100 * t + 6) (by omega)]
  omega

lemma desc_35 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 35) < 288 * t + 35 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 35) (1440 * t + 176) (by omega),
    s_val (1440 * t + 176) (720 * t + 88) (by omega),
    s_val (720 * t + 88) (360 * t + 44) (by omega),
    s_val (360 * t + 44) (180 * t + 22) (by omega)]
  omega

lemma desc_41 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 41) < 288 * t + 41 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 41) (1440 * t + 206) (by omega),
    s_val (1440 * t + 206) (720 * t + 103) (by omega),
    s_val (720 * t + 103) (3600 * t + 516) (by omega),
    s_val (3600 * t + 516) (600 * t + 86) (by omega),
    s_val (600 * t + 86) (300 * t + 43) (by omega),
    s_val (300 * t + 43) (1500 * t + 216) (by omega),
    s_val (1500 * t + 216) (250 * t + 36) (by omega)]
  omega

lemma desc_47 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 47) < 288 * t + 47 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 47) (1440 * t + 236) (by omega),
    s_val (1440 * t + 236) (720 * t + 118) (by omega),
    s_val (720 * t + 118) (360 * t + 59) (by omega),
    s_val (360 * t + 59) (1800 * t + 296) (by omega),
    s_val (1800 * t + 296) (900 * t + 148) (by omega),
    s_val (900 * t + 148) (450 * t + 74) (by omega),
    s_val (450 * t + 74) (225 * t + 37) (by omega)]
  omega

lemma desc_53 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 53) < 288 * t + 53 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 53) (1440 * t + 266) (by omega),
    s_val (1440 * t + 266) (720 * t + 133) (by omega),
    s_val (720 * t + 133) (3600 * t + 666) (by omega),
    s_val (3600 * t + 666) (600 * t + 111) (by omega),
    s_val (600 * t + 111) (200 * t + 37) (by omega)]
  omega

lemma desc_59 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 59) < 288 * t + 59 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 59) (1440 * t + 296) (by omega),
    s_val (1440 * t + 296) (720 * t + 148) (by omega),
    s_val (720 * t + 148) (360 * t + 74) (by omega),
    s_val (360 * t + 74) (180 * t + 37) (by omega)]
  omega

lemma desc_65 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 65) < 288 * t + 65 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 65) (1440 * t + 326) (by omega),
    s_val (1440 * t + 326) (720 * t + 163) (by omega),
    s_val (720 * t + 163) (3600 * t + 816) (by omega),
    s_val (3600 * t + 816) (600 * t + 136) (by omega),
    s_val (600 * t + 136) (300 * t + 68) (by omega),
    s_val (300 * t + 68) (150 * t + 34) (by omega)]
  omega

lemma desc_71 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 71) < 288 * t + 71 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 71) (1440 * t + 356) (by omega),
    s_val (1440 * t + 356) (720 * t + 178) (by omega),
    s_val (720 * t + 178) (360 * t + 89) (by omega),
    s_val (360 * t + 89) (1800 * t + 446) (by omega),
    s_val (1800 * t + 446) (900 * t + 223) (by omega),
    s_val (900 * t + 223) (4500 * t + 1116) (by omega),
    s_val (4500 * t + 1116) (750 * t + 186) (by omega),
    s_val (750 * t + 186) (125 * t + 31) (by omega)]
  omega

lemma desc_83 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 83) < 288 * t + 83 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 83) (1440 * t + 416) (by omega),
    s_val (1440 * t + 416) (720 * t + 208) (by omega),
    s_val (720 * t + 208) (360 * t + 104) (by omega),
    s_val (360 * t + 104) (180 * t + 52) (by omega)]
  omega

lemma desc_89 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 89) < 288 * t + 89 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 89) (1440 * t + 446) (by omega),
    s_val (1440 * t + 446) (720 * t + 223) (by omega),
    s_val (720 * t + 223) (3600 * t + 1116) (by omega),
    s_val (3600 * t + 1116) (600 * t + 186) (by omega),
    s_val (600 * t + 186) (100 * t + 31) (by omega)]
  omega

lemma desc_107 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 107) < 288 * t + 107 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 107) (1440 * t + 536) (by omega),
    s_val (1440 * t + 536) (720 * t + 268) (by omega),
    s_val (720 * t + 268) (360 * t + 134) (by omega),
    s_val (360 * t + 134) (180 * t + 67) (by omega)]
  omega

lemma desc_113 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 113) < 288 * t + 113 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 113) (1440 * t + 566) (by omega),
    s_val (1440 * t + 566) (720 * t + 283) (by omega),
    s_val (720 * t + 283) (3600 * t + 1416) (by omega),
    s_val (3600 * t + 1416) (600 * t + 236) (by omega),
    s_val (600 * t + 236) (300 * t + 118) (by omega),
    s_val (300 * t + 118) (150 * t + 59) (by omega)]
  omega

lemma desc_125 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 125) < 288 * t + 125 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 125) (1440 * t + 626) (by omega),
    s_val (1440 * t + 626) (720 * t + 313) (by omega),
    s_val (720 * t + 313) (3600 * t + 1566) (by omega),
    s_val (3600 * t + 1566) (600 * t + 261) (by omega),
    s_val (600 * t + 261) (200 * t + 87) (by omega)]
  omega

lemma desc_131 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 131) < 288 * t + 131 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 131) (1440 * t + 656) (by omega),
    s_val (1440 * t + 656) (720 * t + 328) (by omega),
    s_val (720 * t + 328) (360 * t + 164) (by omega),
    s_val (360 * t + 164) (180 * t + 82) (by omega)]
  omega

lemma desc_143 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 143) < 288 * t + 143 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 143) (1440 * t + 716) (by omega),
    s_val (1440 * t + 716) (720 * t + 358) (by omega),
    s_val (720 * t + 358) (360 * t + 179) (by omega),
    s_val (360 * t + 179) (1800 * t + 896) (by omega),
    s_val (1800 * t + 896) (900 * t + 448) (by omega),
    s_val (900 * t + 448) (450 * t + 224) (by omega),
    s_val (450 * t + 224) (225 * t + 112) (by omega)]
  omega

lemma desc_155 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 155) < 288 * t + 155 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 155) (1440 * t + 776) (by omega),
    s_val (1440 * t + 776) (720 * t + 388) (by omega),
    s_val (720 * t + 388) (360 * t + 194) (by omega),
    s_val (360 * t + 194) (180 * t + 97) (by omega)]
  omega

lemma desc_161 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 161) < 288 * t + 161 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 161) (1440 * t + 806) (by omega),
    s_val (1440 * t + 806) (720 * t + 403) (by omega),
    s_val (720 * t + 403) (3600 * t + 2016) (by omega),
    s_val (3600 * t + 2016) (600 * t + 336) (by omega),
    s_val (600 * t + 336) (100 * t + 56) (by omega)]
  omega

lemma desc_179 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 179) < 288 * t + 179 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 179) (1440 * t + 896) (by omega),
    s_val (1440 * t + 896) (720 * t + 448) (by omega),
    s_val (720 * t + 448) (360 * t + 224) (by omega),
    s_val (360 * t + 224) (180 * t + 112) (by omega)]
  omega

lemma desc_185 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 185) < 288 * t + 185 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 185) (1440 * t + 926) (by omega),
    s_val (1440 * t + 926) (720 * t + 463) (by omega),
    s_val (720 * t + 463) (3600 * t + 2316) (by omega),
    s_val (3600 * t + 2316) (600 * t + 386) (by omega),
    s_val (600 * t + 386) (300 * t + 193) (by omega),
    s_val (300 * t + 193) (1500 * t + 966) (by omega),
    s_val (1500 * t + 966) (250 * t + 161) (by omega)]
  omega

lemma desc_197 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 197) < 288 * t + 197 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 197) (1440 * t + 986) (by omega),
    s_val (1440 * t + 986) (720 * t + 493) (by omega),
    s_val (720 * t + 493) (3600 * t + 2466) (by omega),
    s_val (3600 * t + 2466) (600 * t + 411) (by omega),
    s_val (600 * t + 411) (200 * t + 137) (by omega)]
  omega

lemma desc_203 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 203) < 288 * t + 203 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 203) (1440 * t + 1016) (by omega),
    s_val (1440 * t + 1016) (720 * t + 508) (by omega),
    s_val (720 * t + 508) (360 * t + 254) (by omega),
    s_val (360 * t + 254) (180 * t + 127) (by omega)]
  omega

lemma desc_209 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 209) < 288 * t + 209 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 209) (1440 * t + 1046) (by omega),
    s_val (1440 * t + 1046) (720 * t + 523) (by omega),
    s_val (720 * t + 523) (3600 * t + 2616) (by omega),
    s_val (3600 * t + 2616) (600 * t + 436) (by omega),
    s_val (600 * t + 436) (300 * t + 218) (by omega),
    s_val (300 * t + 218) (150 * t + 109) (by omega)]
  omega

lemma desc_215 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 215) < 288 * t + 215 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 215) (1440 * t + 1076) (by omega),
    s_val (1440 * t + 1076) (720 * t + 538) (by omega),
    s_val (720 * t + 538) (360 * t + 269) (by omega),
    s_val (360 * t + 269) (1800 * t + 1346) (by omega),
    s_val (1800 * t + 1346) (900 * t + 673) (by omega),
    s_val (900 * t + 673) (4500 * t + 3366) (by omega),
    s_val (4500 * t + 3366) (750 * t + 561) (by omega),
    s_val (750 * t + 561) (250 * t + 187) (by omega)]
  omega

lemma desc_227 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 227) < 288 * t + 227 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 227) (1440 * t + 1136) (by omega),
    s_val (1440 * t + 1136) (720 * t + 568) (by omega),
    s_val (720 * t + 568) (360 * t + 284) (by omega),
    s_val (360 * t + 284) (180 * t + 142) (by omega)]
  omega

lemma desc_233 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 233) < 288 * t + 233 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 233) (1440 * t + 1166) (by omega),
    s_val (1440 * t + 1166) (720 * t + 583) (by omega),
    s_val (720 * t + 583) (3600 * t + 2916) (by omega),
    s_val (3600 * t + 2916) (600 * t + 486) (by omega),
    s_val (600 * t + 486) (100 * t + 81) (by omega)]
  omega

lemma desc_239 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 239) < 288 * t + 239 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 239) (1440 * t + 1196) (by omega),
    s_val (1440 * t + 1196) (720 * t + 598) (by omega),
    s_val (720 * t + 598) (360 * t + 299) (by omega),
    s_val (360 * t + 299) (1800 * t + 1496) (by omega),
    s_val (1800 * t + 1496) (900 * t + 748) (by omega),
    s_val (900 * t + 748) (450 * t + 374) (by omega),
    s_val (450 * t + 374) (225 * t + 187) (by omega)]
  omega

lemma desc_251 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 251) < 288 * t + 251 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 251) (1440 * t + 1256) (by omega),
    s_val (1440 * t + 1256) (720 * t + 628) (by omega),
    s_val (720 * t + 628) (360 * t + 314) (by omega),
    s_val (360 * t + 314) (180 * t + 157) (by omega)]
  omega

lemma desc_257 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 257) < 288 * t + 257 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 257) (1440 * t + 1286) (by omega),
    s_val (1440 * t + 1286) (720 * t + 643) (by omega),
    s_val (720 * t + 643) (3600 * t + 3216) (by omega),
    s_val (3600 * t + 3216) (600 * t + 536) (by omega),
    s_val (600 * t + 536) (300 * t + 268) (by omega),
    s_val (300 * t + 268) (150 * t + 134) (by omega)]
  omega

lemma desc_269 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 269) < 288 * t + 269 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 269) (1440 * t + 1346) (by omega),
    s_val (1440 * t + 1346) (720 * t + 673) (by omega),
    s_val (720 * t + 673) (3600 * t + 3366) (by omega),
    s_val (3600 * t + 3366) (600 * t + 561) (by omega),
    s_val (600 * t + 561) (200 * t + 187) (by omega)]
  omega

lemma desc_275 (t : ℕ) : ∃ k : ℕ, a^[k] (288 * t + 275) < 288 * t + 275 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (288 * t + 275) (1440 * t + 1376) (by omega),
    s_val (1440 * t + 1376) (720 * t + 688) (by omega),
    s_val (720 * t + 688) (360 * t + 344) (by omega),
    s_val (360 * t + 344) (180 * t + 172) (by omega)]
  omega


lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (y : ℕ) (hy : 2 ≤ y) :
    ∃ k : ℕ, a^[k] y < y := by
  rcases (show y % 6 = 0 ∨ y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 ∨ y % 6 = 5 by omega)
    with h | h | h | h | h | h
  · exact ⟨1, by rw [Function.iterate_one, s_val y (y / 6) (by omega)]; omega⟩
  · refine ⟨2, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s_val y (5 * y + 1) (by omega), s_val (5 * y + 1) ((5 * y + 1) / 6) (by omega)]
    omega
  · exact ⟨1, by rw [Function.iterate_one, s_val y (y / 2) (by omega)]; omega⟩
  · exact ⟨1, by rw [Function.iterate_one, s_val y (y / 3) (by omega)]; omega⟩
  · exact ⟨1, by rw [Function.iterate_one, s_val y (y / 2) (by omega)]; omega⟩
  obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 288 ∧ y = 288 * t + s :=
    ⟨y / 288, y % 288, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 288).symm⟩
  interval_cases s
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_11 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_17 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_35 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_41 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_47 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_53 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_59 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_65 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_71 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_83 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_89 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_107 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_113 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_125 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_131 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_143 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_155 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_161 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_179 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_185 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_197 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_203 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_209 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_215 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_227 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_233 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_239 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_251 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_257 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_269 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact desc_275 t
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h1 _ hy (by omega)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a350034.main := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | _ y ih =>
    intro hy
    rcases Nat.lt_or_ge y 2 with hl | hl
    · exact ⟨0, by simp only [Function.iterate_zero, id]; omega⟩
    · obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 y hl
      obtain ⟨j, hj⟩ := ih _ hk (iter_pos k y hy)
      exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

end OMA.R_oeis_a350034_R1
