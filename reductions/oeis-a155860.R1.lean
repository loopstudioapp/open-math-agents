import OMAStatements.S_oeis_a155860
-- Reduction oeis-a155860.R1 of A155860 (odd m > 10 as p + 2^x + 3 * 2^y).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for Sun's conjecture on A155860
H1 is the finite range `m ≤ 10000`, H2 is the open tail `m > 10000`. -/

namespace OMA.R_oeis_a155860_R1

/-- Odd `m` with `10 < m ≤ 10000`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 10 < m → m ≤ 10000 → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧
    p + 2 ^ x + 3 * 2 ^ y = m

/-- Odd `m > 10000`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 10000 < m → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧
    p + 2 ^ x + 3 * 2 ^ y = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a155860.main := by
  intro h1 h2 m hm h10
  by_cases h : m ≤ 10000
  · exact h1 m hm h10 h
  · exact h2 m hm (by omega)

end OMA.R_oeis_a155860_R1
