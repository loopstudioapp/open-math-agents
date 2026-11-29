import OMAReductions.R_oeis_a110096_R1
import Mathlib

-- Step oeis-a110096.R1.H1: hypothesis H1 of reduction oeis-a110096.R1.
-- Credit: @loopstudioapp

/-! `k = 19425` works for every `n ≤ 9`: `19425 + 2^i` is prime for `1 ≤ i ≤ 9`
(19427, 19429, 19433, 19441, 19457, 19489, 19553, 19681, 19937). So the least valid `k`
exists and is positive. -/

theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n h1 h9
  have hk : ∃ k : ℕ, OMA.S_oeis_a110096.IsValid n k := by
    refine ⟨19425, by norm_num, fun i hi => ?_⟩
    rw [Finset.mem_Icc] at hi
    have hi9 : i ≤ 9 := by omega
    obtain ⟨hi1, -⟩ := hi
    interval_cases i <;> norm_num
  classical
  unfold OMA.S_oeis_a110096.a
  rw [dif_pos hk]
  exact (Nat.find_spec hk).1
