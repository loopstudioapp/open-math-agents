import OMAReductions.R_oeis_a083514_R1
import Mathlib

-- Step oeis-a083514.R1.H1: hypothesis H1 of reduction oeis-a083514.R1.
-- Credit: @loopstudioapp

/-! For `n ≤ 2000`, iterating `x ↦ (4/3)⌈x⌉` from `3n+1` reaches an integer above `3n+1`.
Every iterate is `4y/3` with `y = g^[j] (3n+1)` and `g y = ⌈4y/3⌉ = (4y+2)/3`, so the orbit
lives in `ℕ`; one kernel computation finds, for each `n`, a `j < 30` with `3 ∣ g^[j] (3n+1)`
and `3n+1 < 4 (g^[j] (3n+1)) / 3`. -/

namespace OMA.Step_oeis_a083514_R1_H1

open OMA.S_oeis_a083514

/-- `g y = ⌈4y/3⌉`. -/
def g (y : ℕ) : ℕ := (4 * y + 2) / 3

theorem ceil_step (y : ℕ) : ⌈((4 * y : ℕ) : ℚ) / 3⌉ = ((g y : ℕ) : ℤ) := by
  rw [show ((4 * y : ℕ) : ℚ) / 3 = ((4 * y : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
    Rat.ceil_natCast_div_natCast]
  simp only [g]
  omega

theorem iterate_f (N j : ℕ) : f^[j + 1] (N : ℚ) = ((4 * g^[j] N : ℕ) : ℚ) / 3 := by
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, f,
      Int.ceil_natCast]
    push_cast; ring
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [f]
    rw [ceil_step, Int.cast_natCast]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- Some `j < 30` gives an integer iterate above `N`. -/
def good (N : ℕ) : Bool :=
  (List.range 30).any (fun j => g^[j] N % 3 == 0 && decide (N < 4 * g^[j] N / 3))

theorem good_sound {N : ℕ} (h : good N = true) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] (N : ℚ) = (m : ℚ) ∧ (N : ℤ) < m := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨j, -, hj⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
  obtain ⟨h3, hlt⟩ := hj
  have hdvd : 3 ∣ 4 * g^[j] N := Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h3) 4
  refine ⟨j + 1, by omega, ((4 * g^[j] N / 3 : ℕ) : ℤ), ?_, by exact_mod_cast hlt⟩
  rw [iterate_f, Int.cast_natCast, Nat.cast_div hdvd (by norm_num)]
  norm_num

theorem all_good : (List.range 2001).all (fun n => good (3 * n + 1)) = true := by
  decide +kernel

end OMA.Step_oeis_a083514_R1_H1

open OMA.Step_oeis_a083514_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a083514_R1.H1 := by
  intro n hn
  apply good_sound
  have h := all_good
  rw [List.all_eq_true] at h
  exact h n (List.mem_range.mpr (by omega))
