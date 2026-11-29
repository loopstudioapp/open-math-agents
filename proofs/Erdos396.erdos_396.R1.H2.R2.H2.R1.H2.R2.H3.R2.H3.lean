import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H3: if p ^ L divides n + 1 and 1 ≤ j ≤ L,
-- then n % p ^ j = p ^ j - 1, and p ^ j ≥ 2 gives p ^ j ≤ 2 * (p ^ j - 1).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H3 := by
  intro n p L hp _ hL j hj
  have hj' := Finset.mem_Icc.mp hj
  have hdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hj'.2).trans hL
  have h2 : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj'.1
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  have hn : n = p ^ j * (c - 1) + (p ^ j - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add, Nat.mul_one] at hc
    omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hn, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  omega
