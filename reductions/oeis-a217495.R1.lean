import OMAStatements.S_oeis_a217495
-- Reduction oeis-a217495.R1 of A217495 (no Mersenne prime with exponent 2n^2 + 46n + 21).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail
H1 is the finite range `n ≤ 22`, H2 is the open tail `n > 22`. -/

namespace OMA.R_oeis_a217495_R1

open OMA.S_oeis_a217495

/-- The range `n ≤ 22`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 22 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

/-- The range `n > 22`. -/
def H2 : Prop := ∀ n : ℕ, 22 < n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217495.main := by
  intro h1 h2 n hp
  by_cases h : n ≤ 22
  · exact h1 n h hp
  · exact h2 n (by omega) hp

end OMA.R_oeis_a217495_R1
