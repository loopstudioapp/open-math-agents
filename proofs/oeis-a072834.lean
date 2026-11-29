import OMAStatements.S_oeis_a072834
import Mathlib

namespace OMA.H072834
open OMA.S_oeis_a072834

lemma closed (n : ℕ) : a n = 4 * n + pa (n % 4) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 =>
      rw [a, ih n (by omega), show (n + 4) % 4 = n % 4 by omega]
      ring

lemma pa_le (k : ℕ) : pa k ≤ 4 := by
  unfold pa; split_ifs <;> omega

lemma lower (n : ℕ) (hn : 0 < n) : (4 : ℝ) ≤ (a n : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', closed]
  push_cast
  have : (0 : ℝ) ≤ (pa (n % 4) : ℝ) := by positivity
  linarith

lemma upper (n : ℕ) (hn : 0 < n) : (a n : ℝ) / n ≤ 4 + 4 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', closed]
  push_cast
  have : (pa (n % 4) : ℝ) ≤ 4 := by exact_mod_cast pa_le _
  linarith

end OMA.H072834

open OMA.S_oeis_a072834 OMA.H072834 in
theorem OMA.solution : type_of% @OMA.S_oeis_a072834.main := by
  refine ⟨closed, ?_, lower, fun n => by rw [a]⟩
  have h4 : Filter.Tendsto (fun n : ℕ => (4 : ℝ) + 4 / (n : ℝ)) Filter.atTop (nhds 4) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).const_add 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn using lower n hn
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn using upper n hn
