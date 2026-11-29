import OMAStatements.S_oeis_a115041

-- Problem: A115041: every prime p has x^2 + p = y^n with n >= 2.
-- p = 2: 5^2 + 2 = 3^3. Odd p = 2k + 1: k^2 + (2k + 1) = (k + 1)^2.

theorem OMA.solution : type_of% @OMA.S_oeis_a115041.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
  · exact ⟨5, 3, 3, by norm_num, by norm_num⟩
  · exact ⟨k, k + 1, 2, le_rfl, by ring⟩
