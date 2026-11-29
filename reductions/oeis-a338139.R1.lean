import OMAStatements.S_oeis_a338139
-- Reduction oeis-a338139.R1 of A338139 (four squares with x^2 + 26y^2 - 11xy a power of 2).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for the A338139 conjecture
H1 is the finite range `n ≤ 2000`, H2 is the open tail `n > 2000`. -/

namespace OMA.R_oeis_a338139_R1

/-- The range `n ≤ 2000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 2000 → ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

/-- The range `n > 2000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338139.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a338139_R1
