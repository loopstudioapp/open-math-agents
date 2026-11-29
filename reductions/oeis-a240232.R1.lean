import OMAStatements.S_oeis_a240232
-- Reduction oeis-a240232.R1 of A240232 (some a > 0 with p + a and p + a^2 prime).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for the A240232 conjecture
H1 is the finite range `p ≤ 5000`, H2 is the open tail `p > 5000`. -/

namespace OMA.R_oeis_a240232_R1

/-- Primes `p ≤ 5000`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≤ 5000 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

/-- Primes `p > 5000`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5000 < p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240232.main := by
  intro h1 h2 p hp
  by_cases h : p ≤ 5000
  · exact h1 p hp h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a240232_R1
