import OMAStatements.S_oeis_a261671

/-!
Reduction oeis-a261671.R1 of A261671 (f(4m+1) = 12m+3, f(4m+3) = 2m+1 on the odd numbers).

Odd numbers stay odd, so by strong induction it suffices that every odd d outside 1, 9, 33
has an iterate below d.  Writing d = 64 t + r, the branches taken along the first steps depend
only on r and the iterates are affine in t.  For 28 of the 32 odd classes the orbit drops below
d within a few steps, uniformly in t.  The four classes left are d = 1, 9, 33, 49 (mod 64), all
inside d = 1 (mod 8); the small members 1, 9, 33 are the targets and 49 reaches 33 directly.
Each remaining class with d at least 64 is one hypothesis.
-/

namespace OMA.R_oeis_a261671_R1

open OMA.S_oeis_a261671

/-- The class d = 1 (mod 64), d at least 64, has an iterate below d. -/
def H1 : Prop := ∀ d : ℕ, d % 64 = 1 → 64 ≤ d → ∃ k : ℕ, f^[k] d < d

/-- The class d = 9 (mod 64), d at least 64, has an iterate below d. -/
def H2 : Prop := ∀ d : ℕ, d % 64 = 9 → 64 ≤ d → ∃ k : ℕ, f^[k] d < d

/-- The class d = 33 (mod 64), d at least 64, has an iterate below d. -/
def H3 : Prop := ∀ d : ℕ, d % 64 = 33 → 64 ≤ d → ∃ k : ℕ, f^[k] d < d

/-- The class d = 49 (mod 64), d at least 64, has an iterate below d. -/
def H4 : Prop := ∀ d : ℕ, d % 64 = 49 → 64 ≤ d → ∃ k : ℕ, f^[k] d < d

lemma st (x y : ℕ) (h : (x % 4 = 1 ∧ y = 3 * x) ∨ (x % 4 = 3 ∧ y = (x - 1) / 2)) : f x = y := by
  unfold f
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [if_pos h]
  · rw [if_neg (by omega)]

lemma f_odd (x : ℕ) (h : x % 2 = 1) : f x % 2 = 1 := by
  unfold f
  split_ifs <;> omega

lemma iter_odd (k x : ℕ) (h : x % 2 = 1) : f^[k] x % 2 = 1 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact f_odd _ ih

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (d : ℕ) (hd : d % 2 = 1)
    (hne : ¬ (d = 1 ∨ d = 9 ∨ d = 33)) : ∃ k : ℕ, f^[k] d < d := by
  have hr : d % 64 < 64 := Nat.mod_lt _ (by norm_num)
  generalize hs : d % 64 = s at hr
  interval_cases s
  · omega
  · rcases Nat.lt_or_ge d 64 with hl | hl
    · exfalso; apply hne; omega
    · exact h1 d hs hl
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 3 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 3) (32 * t + 1) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 5 := ⟨d / 64, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 5) (192 * t + 15) (by omega)]
    rw [st (192 * t + 15) (96 * t + 7) (by omega)]
    rw [st (96 * t + 7) (48 * t + 3) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 7 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 7) (32 * t + 3) (by omega)]
    omega
  · omega
  · rcases Nat.lt_or_ge d 64 with hl | hl
    · exfalso; apply hne; omega
    · exact h2 d hs hl
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 11 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 11) (32 * t + 5) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 13 := ⟨d / 64, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 13) (192 * t + 39) (by omega)]
    rw [st (192 * t + 39) (96 * t + 19) (by omega)]
    rw [st (96 * t + 19) (48 * t + 9) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 15 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 15) (32 * t + 7) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 17 := ⟨d / 64, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 17) (192 * t + 51) (by omega)]
    rw [st (192 * t + 51) (96 * t + 25) (by omega)]
    rw [st (96 * t + 25) (288 * t + 75) (by omega)]
    rw [st (288 * t + 75) (144 * t + 37) (by omega)]
    rw [st (144 * t + 37) (432 * t + 111) (by omega)]
    rw [st (432 * t + 111) (216 * t + 55) (by omega)]
    rw [st (216 * t + 55) (108 * t + 27) (by omega)]
    rw [st (108 * t + 27) (54 * t + 13) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 19 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 19) (32 * t + 9) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 21 := ⟨d / 64, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 21) (192 * t + 63) (by omega)]
    rw [st (192 * t + 63) (96 * t + 31) (by omega)]
    rw [st (96 * t + 31) (48 * t + 15) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 23 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 23) (32 * t + 11) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 25 := ⟨d / 64, by omega⟩
    refine ⟨6, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 25) (192 * t + 75) (by omega)]
    rw [st (192 * t + 75) (96 * t + 37) (by omega)]
    rw [st (96 * t + 37) (288 * t + 111) (by omega)]
    rw [st (288 * t + 111) (144 * t + 55) (by omega)]
    rw [st (144 * t + 55) (72 * t + 27) (by omega)]
    rw [st (72 * t + 27) (36 * t + 13) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 27 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 27) (32 * t + 13) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 29 := ⟨d / 64, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 29) (192 * t + 87) (by omega)]
    rw [st (192 * t + 87) (96 * t + 43) (by omega)]
    rw [st (96 * t + 43) (48 * t + 21) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 31 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 31) (32 * t + 15) (by omega)]
    omega
  · omega
  · rcases Nat.lt_or_ge d 64 with hl | hl
    · exfalso; apply hne; omega
    · exact h3 d hs hl
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 35 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 35) (32 * t + 17) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 37 := ⟨d / 64, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 37) (192 * t + 111) (by omega)]
    rw [st (192 * t + 111) (96 * t + 55) (by omega)]
    rw [st (96 * t + 55) (48 * t + 27) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 39 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 39) (32 * t + 19) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 41 := ⟨d / 64, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 41) (192 * t + 123) (by omega)]
    rw [st (192 * t + 123) (96 * t + 61) (by omega)]
    rw [st (96 * t + 61) (288 * t + 183) (by omega)]
    rw [st (288 * t + 183) (144 * t + 91) (by omega)]
    rw [st (144 * t + 91) (72 * t + 45) (by omega)]
    rw [st (72 * t + 45) (216 * t + 135) (by omega)]
    rw [st (216 * t + 135) (108 * t + 67) (by omega)]
    rw [st (108 * t + 67) (54 * t + 33) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 43 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 43) (32 * t + 21) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 45 := ⟨d / 64, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 45) (192 * t + 135) (by omega)]
    rw [st (192 * t + 135) (96 * t + 67) (by omega)]
    rw [st (96 * t + 67) (48 * t + 33) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 47 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 47) (32 * t + 23) (by omega)]
    omega
  · omega
  · rcases Nat.lt_or_ge d 64 with hl | hl
    · obtain rfl : d = 49 := by omega
      exact ⟨16, by decide⟩
    · exact h4 d hs hl
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 51 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 51) (32 * t + 25) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 53 := ⟨d / 64, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 53) (192 * t + 159) (by omega)]
    rw [st (192 * t + 159) (96 * t + 79) (by omega)]
    rw [st (96 * t + 79) (48 * t + 39) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 55 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 55) (32 * t + 27) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 57 := ⟨d / 64, by omega⟩
    refine ⟨6, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 57) (192 * t + 171) (by omega)]
    rw [st (192 * t + 171) (96 * t + 85) (by omega)]
    rw [st (96 * t + 85) (288 * t + 255) (by omega)]
    rw [st (288 * t + 255) (144 * t + 127) (by omega)]
    rw [st (144 * t + 127) (72 * t + 63) (by omega)]
    rw [st (72 * t + 63) (36 * t + 31) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 59 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 59) (32 * t + 29) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 61 := ⟨d / 64, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 61) (192 * t + 183) (by omega)]
    rw [st (192 * t + 183) (96 * t + 91) (by omega)]
    rw [st (96 * t + 91) (48 * t + 45) (by omega)]
    omega
  · omega
  · obtain ⟨t, rfl⟩ : ∃ t, d = 64 * t + 63 := ⟨d / 64, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (64 * t + 63) (32 * t + 31) (by omega)]
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a261671.main := by
  intro h1 h2 h3 h4 d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd
    by_cases hin : d = 1 ∨ d = 9 ∨ d = 33
    · refine ⟨0, ?_⟩
      rcases hin with rfl | rfl | rfl <;> decide
    obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 d hd2 hin
    obtain ⟨j, hj⟩ := ih _ hk (Nat.odd_iff.mpr (iter_odd k d hd2))
    exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

end OMA.R_oeis_a261671_R1
