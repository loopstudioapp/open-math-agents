import OMAStatements.S_oeis_a282933
-- Reduction oeis-a282933.R1 of A282933 (x^4 + y^2 + z^2 + w^2 with 8y^2 - 8yz + 9z^2 a square).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for Sun's conjecture on A282933
H1 is the finite range `n ≤ 2000`, H2 is the open tail `n > 2000`. -/

namespace OMA.R_oeis_a282933_R1

/-- `0 < n ≤ 2000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 2000 → ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (8 * y ^ 2 - 8 * y * z + 9 * z ^ 2 : ℤ)

/-- `n > 2000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (8 * y ^ 2 - 8 * y * z + 9 * z ^ 2 : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282933.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a282933_R1
