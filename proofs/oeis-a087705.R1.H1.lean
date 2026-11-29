import OMAReductions.R_oeis_a087705_R1
import Mathlib

-- Step oeis-a087705.R1.H1: hypothesis H1 of reduction oeis-a087705.R1.
-- Credit: @loopstudioapp

/-! For `2 ≤ n ≤ 2000`, iterating `x ↦ (5/3)⌊x⌋` from `n` reaches an integer above `n`.
After the first step every iterate is `5y/3` with `y = g^[j] n` and `g y = ⌊5y/3⌋`, so the
whole orbit lives in `ℕ`; one kernel computation finds, for each `n`, a `j < 25` with
`3 ∣ g^[j] n` and `n < 5 (g^[j] n) / 3`. -/

namespace OMA.Step_oeis_a087705_R1_H1

open OMA.S_oeis_a087705

/-- `g y = ⌊5y/3⌋`. -/
def g (y : ℕ) : ℕ := 5 * y / 3

theorem iterate_f (n j : ℕ) : f^[j + 1] (n : ℚ) = ((5 * g^[j] n : ℕ) : ℚ) / 3 := by
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, f,
      Int.floor_natCast]
    push_cast; ring
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [f]
    rw [show ((5 * g^[j] n : ℕ) : ℚ) / 3 = ((5 * g^[j] n : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
      Rat.floor_natCast_div_natCast, ← Int.natCast_div, Int.cast_natCast]
    simp only [g, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- Some `j < 25` gives an integer iterate above `n`. -/
def good (n : ℕ) : Bool :=
  (List.range 25).any (fun j => g^[j] n % 3 == 0 && decide (n < 5 * g^[j] n / 3))

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨j, -, hj⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
  obtain ⟨h3, hlt⟩ := hj
  have hdvd : 3 ∣ 5 * g^[j] n := Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h3) 5
  have hval : f^[j + 1] (n : ℚ) = ((5 * g^[j] n / 3 : ℕ) : ℚ) := by
    rw [iterate_f, Nat.cast_div hdvd (by norm_num)]
    norm_num
  refine ⟨j + 1, ?_, ?_⟩
  · rw [hval]; exact Rat.den_natCast _
  · rw [hval]; exact_mod_cast hlt

theorem all_good : (List.range' 2 1999).all good = true := by decide +kernel

end OMA.Step_oeis_a087705_R1_H1

open OMA.Step_oeis_a087705_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a087705_R1.H1 := by
  intro n h1 h2
  apply good_sound
  have h := all_good
  rw [List.all_eq_true] at h
  exact h n (List.mem_range'_1.mpr ⟨h1, by omega⟩)
