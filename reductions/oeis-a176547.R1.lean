import OMAStatements.S_oeis_a176547
-- Reduction oeis-a176547.R1 of A176547 (no Mersenne prime with exponent 2n^2 + 6n + 1).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail
H1 is the finite range `n ≤ 23`, H2 is the open tail `n > 23`. -/

namespace OMA.R_oeis_a176547_R1

/-- The range `n ≤ 23`. -/
def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 23 → p = 2 * n ^ 2 + 6 * n + 1 → Nat.Prime p → ¬ Nat.Prime (2 ^ p - 1)

/-- The range `n > 23`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 23 < n → p = 2 * n ^ 2 + 6 * n + 1 → Nat.Prime p → ¬ Nat.Prime (2 ^ p - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176547.main := by
  intro h1 h2 n p hp hpr
  by_cases h : n ≤ 23
  · exact h1 n p h hp hpr
  · exact h2 n p (by omega) hp hpr

end OMA.R_oeis_a176547_R1
