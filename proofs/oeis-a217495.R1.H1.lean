import OMAReductions.R_oeis_a217495_R1
import Mathlib

-- Step oeis-a217495.R1.H1: hypothesis H1 of reduction oeis-a217495.R1.
-- Credit: @loopstudioapp

/-! For `n ≤ 22`, `f n = 2n^2 + 46n + 21` is prime only for `n = 11, 17, 20`, and then
`2^(f n) - 1` has the explicit proper factor (n = 11: 1591805393, n = 17: 8287, n = 20: 1002817), checked by a kernel computation.
The other values of `f n` are composite (`norm_num`). -/

theorem OMA.solution : OMA.R_oeis_a217495_R1.H1 := by
  intro n hn hp
  unfold OMA.S_oeis_a217495.f at hp ⊢
  interval_cases n
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact Nat.not_prime_of_dvd_of_lt (m := 1591805393) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact Nat.not_prime_of_dvd_of_lt (m := 8287) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact Nat.not_prime_of_dvd_of_lt (m := 1002817) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
