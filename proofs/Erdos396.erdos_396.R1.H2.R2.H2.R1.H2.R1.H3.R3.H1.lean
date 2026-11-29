import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H1: 2 * (n / q) ≤ (2 * n) / q.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3.H1 := by
  intro n p j _
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))]
  calc 2 * (n / p ^ j) * p ^ j = 2 * (n / p ^ j * p ^ j) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ j))
