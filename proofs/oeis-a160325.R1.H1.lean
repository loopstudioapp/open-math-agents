import OMAReductions.R_oeis_a160325_R1
import Mathlib

-- Step oeis-a160325.R1.H1: hypothesis H1 of reduction oeis-a160325.R1.
-- Credit: @loopstudioapp

/-! For `n ≤ 1000`, `n` is `t(t+1)/2 + (2j)^2 + k(3k-1)/2`. For each `n` a kernel
computation searches `k < 30` and `j < 20`, and tests whether the remainder is triangular
with `t = (⌊√(8r+1)⌋ - 1)/2`. -/

namespace OMA.Step_oeis_a160325_R1_H1

/-- The candidate index of a triangular number `r`. -/
def troot (r : ℕ) : ℕ := (Nat.sqrt (8 * r + 1) - 1) / 2

/-- `r` is triangular, witnessed by `troot r`. -/
def tri (r : ℕ) : Bool := troot r * (troot r + 1) / 2 == r

/-- Some `k < 30`, `j < 20` leave a triangular remainder. -/
def good (n : ℕ) : Bool :=
  (List.range 30).any (fun k => (List.range 20).any (fun j =>
    decide (k * (3 * k - 1) / 2 + (2 * j) ^ 2 ≤ n) &&
      tri (n - (k * (3 * k - 1) / 2 + (2 * j) ^ 2))))

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨k, -, hk⟩ := h
  rw [List.any_eq_true] at hk
  obtain ⟨j, -, hj⟩ := hk
  rw [Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨hle, htri⟩ := hj
  unfold tri at htri
  rw [beq_iff_eq] at htri
  refine ⟨troot (n - (k * (3 * k - 1) / 2 + (2 * j) ^ 2)), j, k, ?_⟩
  rw [htri]
  omega

theorem all_good : (List.range 1001).all good = true := by decide +kernel

end OMA.Step_oeis_a160325_R1_H1

open OMA.Step_oeis_a160325_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a160325_R1.H1 := by
  intro n hn
  apply good_sound
  have h := all_good
  rw [List.all_eq_true] at h
  exact h n (List.mem_range.mpr (by omega))
