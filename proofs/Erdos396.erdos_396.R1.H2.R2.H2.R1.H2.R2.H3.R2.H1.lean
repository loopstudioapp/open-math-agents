import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H1: (2 * n) / q - 2 * (n / q) ≤ 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := Nat.pow_pos hp
  have e1 := Nat.div_add_mod n (p ^ j)
  have h1 := Nat.mod_lt n hq
  have key : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  omega
