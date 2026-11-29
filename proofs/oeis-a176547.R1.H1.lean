import OMAReductions.R_oeis_a176547_R1
import Mathlib

-- Step oeis-a176547.R1.H1: hypothesis H1 of reduction oeis-a176547.R1.
-- Credit: @loopstudioapp

/-! For `n ≤ 23`, `p = 2n^2 + 6n + 1` is prime only for `n = 3, 6, 15, 18, 21`, and then
`2^p - 1` has the explicit proper factor (n = 3: 223, n = 6: 745988807, n = 15: 4312790327, n = 18: 9815263, n = 21: 3454817), checked by a kernel computation of
`(2^p - 1) % q`. The other `p` are composite (`norm_num`). -/

theorem OMA.solution : OMA.R_oeis_a176547_R1.H1 := by
  intro n p hn hpdef hp
  subst hpdef
  interval_cases n
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact Nat.not_prime_of_dvd_of_lt (m := 223) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact Nat.not_prime_of_dvd_of_lt (m := 745988807) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact Nat.not_prime_of_dvd_of_lt (m := 4312790327) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact Nat.not_prime_of_dvd_of_lt (m := 9815263) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact Nat.not_prime_of_dvd_of_lt (m := 3454817) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
